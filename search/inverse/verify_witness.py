#!/usr/bin/env python3
"""Exact positive steady-state verification over QQ for Project 001.

JSON inputs: {"reactions": [...]}, {"parameters21": [...]}, or
{"parameters15": [...]}. Reactions use the seed format (species lists) or
complex indices from REDUCTION_SPEC.md. Coefficient vectors can be flat or
three rows. Each five-coordinate row omits the last coordinate of each
simplex: (a0,a1,a2,a4,a5), with a3 and a6 recovered by subtraction.
Normalized inputs may provide normalization.reference_state and
normalization.equation_sums to restore the original mass-action ODE.
"""

from __future__ import annotations

import argparse
import json
from itertools import count

import shlex
from pathlib import Path
import sys

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
import mpmath as mp
import sympy as sp


PROJECT = Path(__file__).resolve().parents[2]
RUN_DIR = PROJECT / "experiments/runs/inverse"
VARIABLES = sp.symbols("x y z")
X, Y, Z = VARIABLES
T = sp.Symbol("t")
SPECIES = ("A", "B", "C")
COMPLEXES = ((), ("A",), ("B",), ("C",), ("A", "B"), ("A", "C"),
             ("B", "C"), SPECIES)
MONOMIALS = (sp.S.One, X, Y, Z, X*Y, X*Z, Y*Z)
SIGNED_MONOMIAL_INDICES = ((0, 2, 3, 6, 1, 4, 5),
                           (0, 1, 3, 5, 2, 4, 6),
                           (0, 1, 2, 4, 3, 5, 6))
SIGNS = (1, 1, 1, 1, -1, -1, -1)


def rational(value):
    """Require an exact rate or parameter, never a binary float."""
    if isinstance(value, (float, sp.Float, bool)):
        raise ValueError(f"Use an integer or exact rational string: {value!r}")
    return sp.Rational(value)


def write_json(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(payload, indent=2, allow_nan=False) + "\n")
    temporary.replace(path)


def command_line():
    return shlex.join(["OPENBLAS_NUM_THREADS=2", "python3", "-B", *sys.argv])


def complex_index(value):
    if type(value) is int and 0 <= value < len(COMPLEXES):
        return value
    if isinstance(value, (list, tuple)):
        return COMPLEXES.index(tuple(sorted(value)))
    raise ValueError(f"Invalid complex: {value!r}")


def reaction_polynomials(reactions):
    """Reconstruct exact mass-action polynomials, summing duplicate reactions."""
    field = [0, 0, 0]
    for reaction in reactions:
        reactant = complex_index(reaction["reactant"])
        product = complex_index(reaction["product"])
        rate = rational(reaction["rate"])
        if reactant >= 7 or rate < 0:
            raise ValueError(f"Invalid reaction: {reaction!r}")
        for i, species in enumerate(SPECIES):
            change = int(species in COMPLEXES[product]) - int(species in COMPLEXES[reactant])
            field[i] += change * rate * MONOMIALS[reactant]
    return tuple(sp.Poly(eq, *VARIABLES, domain=sp.QQ) for eq in field)


def coefficient_rows(values, width):
    if len(values) == 3 and all(isinstance(row, (list, tuple)) for row in values):
        rows = values
    else:
        rows = [values[i:i + width] for i in range(0, len(values), width)]
    if len(rows) != 3 or any(len(row) != width for row in rows):
        raise ValueError(f"Expected three rows of {width} coefficients")
    return tuple(tuple(map(rational, row)) for row in rows)


def coefficients_from_field(field):
    return tuple(tuple(sign * eq.coeff_monomial(MONOMIALS[index])
                       for index, sign in zip(indices, SIGNS, strict=True))
                 for eq, indices in zip(field, SIGNED_MONOMIAL_INDICES, strict=True))


def lift_reactions(rows):
    """Lift the sign-constrained coefficient rows to single-species reactions."""
    reactions = []
    for species, indices, row in zip(SPECIES, SIGNED_MONOMIAL_INDICES, rows, strict=True):
        for index, sign, rate in zip(indices, SIGNS, row, strict=True):
            if rate < 0:
                raise ValueError("Zero-one coefficients must be nonnegative")
            if rate:
                reactant = set(COMPLEXES[index])
                product = reactant.symmetric_difference({species})
                if (species in product) != (sign > 0):
                    raise ArithmeticError("Basis reaction changes a species in the wrong direction")
                reactions.append({"reactant": sorted(reactant), "product": sorted(product),
                                  "rate": str(rate)})
    return reactions


def parameter_polynomials(rows):
    return tuple(sp.Poly(sum(sign * rate * MONOMIALS[index]
                             for index, sign, rate in zip(indices, SIGNS, row, strict=True)),
                         *VARIABLES, domain=sp.QQ)
                 for indices, row in zip(SIGNED_MONOMIAL_INDICES, rows, strict=True))


def evaluate(poly, coordinates):
    """Evaluate a SymPy polynomial in a ring supporting +, * and powers."""
    value = sp.S.Zero
    for powers, coefficient in poly.terms():
        term = coefficient
        for coordinate, power in zip(coordinates, powers, strict=True):
            if power:
                term = coordinate**power * term
        value = term + value
    return value


class Interval:
    """Closed exact rational interval with outward enclosure by construction."""

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        endpoints = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return Interval(min(endpoints), max(endpoints))

    __radd__ = __add__
    __rmul__ = __mul__

    def __pow__(self, power):
        if power % 2 == 0 and self.lo <= 0 <= self.hi:
            return Interval(0, max(abs(self.lo), abs(self.hi))**power)
        endpoints = (self.lo**power, self.hi**power)
        return Interval(min(endpoints), max(endpoints))

    @property
    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        if self.lo == self.hi == 0:
            return 0
        return None

    def strings(self):
        return [str(self.lo), str(self.hi)]


def interval_evaluation(poly, boxes):
    value = evaluate(poly, boxes)
    return value if isinstance(value, Interval) else Interval(value)


def pure_eliminant(basis, variable):
    return next(sp.Poly(g, variable, domain=sp.QQ).sqf_part().monic().as_expr()
                for g in basis if g.free_symbols == {variable})


def finite_representation(equations, coordinates):
    """Return a square-free shape basis (t, coordinate polynomials) over QQ.

    The square-free coordinate eliminants cut out the same point set and
    make the ideal radical: the ambient quotient becomes a product of fields.
    A separating linear projection then has a lex basis in shape position.
    """
    basis = sp.groebner(equations, *coordinates, domain=sp.QQ)
    if list(basis) == [1]:
        return None
    if not basis.is_zero_dimensional:
        raise ArithmeticError("Expected a finite algebraic set")
    radical = list(basis)
    for variable in coordinates:
        ordered = tuple(v for v in coordinates if v != variable) + (variable,)
        variable_basis = (basis if ordered == coordinates else
                          sp.groebner(basis, *ordered, domain=sp.QQ))
        radical.append(pure_eliminant(variable_basis, variable))

    others, last = coordinates[:-1], coordinates[-1]
    # A pair of points excludes only finitely many slopes, even for a high fiber.
    for slope in count():
        result = project_shape(radical, others, last, slope)
        if result is not None:
            return result


def project_shape(equations, others, last, slope):
    shift = sum(slope**i * variable for i, variable in enumerate(reversed(others), 1))
    basis = sp.groebner([eq.subs(last, T - shift) for eq in equations],
                        *others, T, domain=sp.QQ)
    if len(basis.polys) != len(others) + 1:
        return None
    values = {}
    for variable in others:
        for eq in basis:
            expression = variable - eq
            if expression.free_symbols <= {T}:
                values[variable] = expression
                break
        else:
            return None
    values[last] = (T - shift).subs(values, simultaneous=True)
    return sp.Poly(pure_eliminant(basis, T), T, domain=sp.QQ), values


def intervals(poly):
    return [bounds for bounds, multiplicity in poly.intervals(eps=sp.Rational(1, 10**8))]


def refine(poly, bounds):
    lo, hi = bounds
    if lo == hi:
        return bounds
    return poly.refine_root(lo, hi, eps=min((hi - lo)/32, sp.Rational(1, 10**64)))


def has_positive_root(poly):
    if poly.is_zero:
        return True
    return poly.count_roots(0, sp.oo) > int(poly.eval(0) == 0)


def positive_curve(factor, u, v):
    """Detect positive arcs by sampling every regular vertical cell exactly."""
    if not factor.has(u):
        return has_positive_root(sp.Poly(factor, v, domain=sp.QQ))
    if not factor.has(v):
        return has_positive_root(sp.Poly(factor, u, domain=sp.QQ))
    critical = sp.Poly(sp.LC(sp.Poly(factor, u)) * factor.subs(u, 0)
                       * sp.resultant(factor, sp.diff(factor, u), u), v, domain=sp.QQ)
    critical = critical.sqf_part()
    cuts = []
    for lo, hi in intervals(critical):
        while lo <= 0 < hi:
            lo, hi = refine(critical, (lo, hi))
        if lo > 0:
            cuts.append((lo, hi))
    previous = sp.S.Zero
    for lo, hi in cuts:
        # A shared endpoint of two open isolators is a valid sample.
        sample = (previous + lo)/2
        if has_positive_root(sp.Poly(factor.subs(v, sample), u, domain=sp.QQ)):
            return True
        previous = hi
    return has_positive_root(sp.Poly(factor.subs(v, previous + 1), u, domain=sp.QQ))


def mp_number(number):
    numerator, denominator = number.as_numer_denom()
    return mp.mpf(int(numerator)) / int(denominator)


def jacobian_data(field):
    jacobian = sp.Matrix([eq.as_expr() for eq in field]).jacobian(VARIABLES)
    a1, a2, a3 = jacobian.charpoly().all_coeffs()[1:]
    tests = (a1, a2, a3, a1*a2 - a3)
    return jacobian, tuple(sp.Poly(test, *VARIABLES, domain=sp.QQ) for test in tests)


def eigenvalues(jacobian, coordinates, characteristic):
    # Evaluate at exact rational interval midpoints with guard digits for eig().
    with mp.workdps(75):
        exact = jacobian.subs(dict(zip(VARIABLES, coordinates, strict=True)))
        try:
            values = mp.eig(mp.matrix([[mp_number(value) for value in row]
                                       for row in exact.tolist()]), left=False, right=False)
        except (RuntimeError, ZeroDivisionError):
            # Defective or multiple eigenvalues may be ill-conditioned numerically.
            lam = sp.Symbol("lambda")
            poly = sp.Poly(lam**3 + sum(value * lam**power for value, power in
                                       zip(characteristic, (2, 1, 0), strict=True)), lam)
            values = [mp.mpc(str(sp.re(root.evalf(70))), str(sp.im(root.evalf(70))))
                      for root in poly.all_roots(radicals=False)]
        values = sorted(values, key=lambda value: (mp.re(value), mp.im(value)))
        return [[mp.nstr(mp.re(value), 50), mp.nstr(mp.im(value), 50)] for value in values]


def certify_finite(representation, pivot, numerator, denominator, field, jacobian,
                   hurwitz, exclude=None):
    if representation is None:
        return []
    eliminant, polynomials = representation
    roots = []
    for factor, _ in eliminant.factor_list()[1]:
        def reduce(expression):
            return sp.Poly(expression, T, domain=sp.QQ).rem(factor)

        values = {variable: reduce(poly).as_expr() for variable, poly in polynomials.items()}
        divisor = reduce(denominator.subs(values, simultaneous=True))
        if divisor.is_zero:
            continue
        inverse = sp.invert(divisor, factor)
        values[pivot] = (reduce(numerator.subs(values, simultaneous=True))*inverse).rem(factor).as_expr()
        if exclude is not None and reduce(exclude.subs(values, simultaneous=True)).is_zero:
            continue
        ordered_values = tuple(values[v] for v in VARIABLES)
        residuals = [reduce(evaluate(eq, ordered_values)) for eq in field]
        if any(not residual.is_zero for residual in residuals):
            raise ArithmeticError("Exact substitution into the original field failed")
        signs_polys = [reduce(evaluate(test, ordered_values)) for test in hurwitz]
        coordinate_polys = tuple(reduce(expr) for expr in ordered_values)
        if any(poly.is_zero for poly in coordinate_polys):
            continue
        for initial in intervals(factor):
            bounds = refine(factor, initial)
            while True:
                t_box = (Interval(*bounds),)
                boxes = [interval_evaluation(poly, t_box) for poly in coordinate_polys]
                if any(box.sign == -1 for box in boxes):
                    break
                sign_boxes = [interval_evaluation(poly, t_box) for poly in signs_polys]
                if (all(box.sign == 1 for box in boxes)
                        and all(box.sign is not None for box in sign_boxes)):
                    roots.append({"bounds": bounds, "factor": factor,
                                  "coordinates": coordinate_polys, "signs": sign_boxes})
                    break
                bounds = refine(factor, bounds)
    # The projection distinguishes the finite roots. Refine further if an
    # axis-aligned coordinate box itself does not yet distinguish a pair.
    while True:
        all_boxes = [[interval_evaluation(poly, (Interval(*root["bounds"]),))
                      for poly in root["coordinates"]] for root in roots]
        overlapping = {i for i, a in enumerate(all_boxes) for j, b in enumerate(all_boxes)
                       if i != j and all(x.lo <= y.hi and y.lo <= x.hi for x, y in zip(a, b))}
        if not overlapping:
            break
        for i in overlapping:
            roots[i]["bounds"] = refine(roots[i]["factor"], roots[i]["bounds"])

    report = []
    for root, boxes in zip(roots, all_boxes, strict=True):
        residual_boxes = [interval_evaluation(eq, boxes) for eq in field]
        if any(not (box.lo <= 0 <= box.hi) for box in residual_boxes):
            raise ArithmeticError("Rational residual interval excluded zero")
        signs = [box.sign for box in root["signs"]]
        if all(sign == 1 for sign in signs):
            stability = "asymptotically_stable"
        elif -1 in signs:
            stability = "unstable"
        else:
            stability = "nonhyperbolic_inconclusive"
        # a3 = -det(J). Its reduced field value is zero exactly or has
        # the certified sign of its rational interval at this root.
        determinant = root["signs"][2]
        midpoint = sum(root["bounds"])/2
        approximations = tuple(poly.eval(midpoint) for poly in root["coordinates"])
        characteristic = tuple(evaluate(test, approximations) for test in hurwitz[:3])
        report.append({
            "coordinates_50d": [str(value.evalf(50)) for value in approximations],
            "box": [box.strings() for box in boxes],
            "eliminant_factor": str(root["factor"].as_expr()),
            "t_interval": list(map(str, root["bounds"])),
            "coordinate_polynomials": [str(poly.as_expr()) for poly in root["coordinates"]],
            "residual_intervals": [box.strings() for box in residual_boxes],
            "det_j_interval": [str(-determinant.hi), str(-determinant.lo)],
            "det_j_sign": -signs[2], "nondegenerate": signs[2] != 0,
            "routh_hurwitz_signs": dict(zip(("a1", "a2", "a3", "a1*a2-a3"), signs)),
            "eigenvalues_real_imag_50d": eigenvalues(jacobian, approximations, characteristic),
            "stability": stability,
        })
    return report


def verify_field(field, *, allow_unsigned=False):
    """Verify the given ODE. The unsigned control uses a definite x denominator."""
    expressions = [eq.as_expr() for eq in field]
    report = {"evidence": "T2: Exact Symbolic", "ode": list(map(str, expressions)),
              "stability_field": "reported ODE, without row scaling",
              "roots": [], "positive_loci": []}
    if not any(expressions):
        report["positive_loci"].append({"description": "entire positive orthant"})
    else:
        # For a chemical field a one-sided nonzero row has no positive zero.
        one_sided = any(eq and (min(eq.coeffs()) > 0 or max(eq.coeffs()) < 0) for eq in field)
        if not one_sided:
            row = next(i for i, eq in enumerate(expressions) if eq != 0)
            pivot = VARIABLES[row]
            u, v = other = tuple(variable for variable in VARIABLES if variable != pivot)
            numerator = expressions[row].subs(pivot, 0)
            denominator = -sp.diff(expressions[row], pivot)
            den_coeffs = sp.Poly(denominator, *other, domain=sp.QQ).coeffs()
            if not den_coeffs or min(den_coeffs)*max(den_coeffs) < 0 or denominator == 0:
                raise ValueError("The elimination row needs a denominator of definite sign")
            reduced = [sp.Poly(denominator*eq.subs(pivot, 0) + numerator*sp.diff(eq, pivot),
                               *other, domain=sp.QQ)
                       for i, eq in enumerate(expressions) if i != row]
            f, g = reduced
            common = sp.gcd(f, g)
            resultants = [sp.resultant(f.as_expr(), g.as_expr(), variable) for variable in other]
            report["elimination"] = {"pivot": str(pivot), "numerator": str(numerator),
                                     "denominator": str(denominator),
                                     "cleared_equations": [str(eq.as_expr()) for eq in reduced],
                                     "resultants": dict(zip(map(str, other), map(str, resultants))),
                                     "common_factor": str(common.as_expr())}
            jacobian, hurwitz = jacobian_data(field)
            if common.is_zero:
                report["positive_loci"].append({"description": "all positive pairs under the lift",
                                                "degenerate": True})
            else:
                off_curve = [eq.exquo(common).as_expr() for eq in reduced]
                off_resultants = (resultants if common.total_degree() == 0 else
                                  [sp.resultant(*off_curve, variable) for variable in other])
                for polynomial, variable in zip(off_resultants, reversed(other), strict=True):
                    if polynomial:
                        off_curve.append(sp.Poly(polynomial, variable, domain=sp.QQ).sqf_part().as_expr())
                pieces = [(off_curve, common.as_expr())]
                excluded = sp.S.One
                for factor, _ in common.sqf_part().factor_list()[1]:
                    if allow_unsigned:
                        raise ValueError("Unsigned control verification expects a finite steady-state system")
                    h = factor.as_expr()
                    if positive_curve(h, u, v):
                        report["positive_loci"].append({"equation": str(h), "degenerate": True})
                    # A positive real isolated point of a complex curve must be singular.
                    # Include singular points even if there are also real arcs on this factor.
                    pieces.append(((h, sp.diff(h, u), sp.diff(h, v)), excluded))
                    excluded *= h
                for equations, exclude in pieces:
                    representation = finite_representation(equations, other)
                    roots = certify_finite(representation, pivot, numerator, denominator, field,
                                           jacobian, hurwitz, exclude)
                    report["roots"].extend(roots)
    report["roots"].sort(key=lambda root: tuple(sp.Rational(value) for value in root["coordinates_50d"]))
    report["num_positive"] = "infinite" if report["positive_loci"] else len(report["roots"])
    report["num_positive_nondegenerate"] = sum(root["nondegenerate"] for root in report["roots"])
    report["num_stable"] = sum(root["stability"] == "asymptotically_stable" for root in report["roots"])
    report["num_stability_inconclusive"] = sum(root["stability"] == "nonhyperbolic_inconclusive"
                                               for root in report["roots"])
    return report


def with_chemical_lift(field, rows, *, reactions=None, restored=None):
    basis_reactions = lift_reactions(rows)
    if reaction_polynomials(basis_reactions) != field:
        raise ArithmeticError("Lifted reactions changed the vector field")
    report = verify_field(field)
    report.update({"parameters21": [list(map(str, row)) for row in rows],
                   "basis_reactions": basis_reactions, "ode_identity_verified": True,
                   "stoichiometric_rank": len({i for i, row in enumerate(rows) if any(row)}),
                   "quadratic_reactant_present": any(len(r["reactant"]) == 2 for r in basis_reactions)})
    if reactions is not None:
        report["reactions"] = [dict(r, rate=str(rational(r["rate"]))) for r in reactions]
        changes = []
        for reaction in reactions:
            reactant = COMPLEXES[complex_index(reaction["reactant"])]
            product = COMPLEXES[complex_index(reaction["product"])]
            if rational(reaction["rate"]) > 0:
                changes.append([int(s in product) - int(s in reactant) for s in SPECIES])
        report["stoichiometric_rank"] = sp.Matrix(changes).rank()
        report["quadratic_reactant_present"] = any(
            len(COMPLEXES[complex_index(r["reactant"])]) == 2
            and complex_index(r["reactant"]) != complex_index(r["product"]) and rational(r["rate"]) > 0
            for r in reactions)
    if restored:
        report["normalization"] = restored
    return report


def verify_reactions(reactions):
    field = reaction_polynomials(reactions)
    return with_chemical_lift(field, coefficients_from_field(field), reactions=reactions)


def verify_parameters(values, *, normalized=False, normalization=None):
    if normalized:
        rows = tuple((a, b, c, 1-a-b-c, d, e, 1-d-e)
                     for a, b, c, d, e in coefficient_rows(values, 5))
    else:
        rows = coefficient_rows(values, 7)
    if any(rate < 0 for row in rows for rate in row):
        raise ValueError("All coefficients, including omitted simplex entries, must be nonnegative")
    restored = None
    if normalization is not None:
        if not normalized:
            raise ValueError("Restoration metadata applies only to parameters15")
        state = tuple(map(rational, normalization["reference_state"]))
        scales = tuple(map(rational, normalization["equation_sums"]))
        if len(state) != 3 or len(scales) != 3 or min(*state, *scales) <= 0:
            raise ValueError("Expected three positive reference coordinates and three positive sums")
        monomial_values = [m.subs(dict(zip(VARIABLES, state))) for m in MONOMIALS]
        rows = tuple(tuple(scale * coefficient / monomial_values[index]
                           for index, coefficient in zip(indices, row, strict=True))
                     for indices, scale, row in zip(SIGNED_MONOMIAL_INDICES, scales, rows, strict=True))
        restored = {"reference_state": list(map(str, state)), "equation_sums": list(map(str, scales))}
    return with_chemical_lift(parameter_polynomials(rows), rows, restored=restored)


def verify_seeds():
    seeds = json.loads((PROJECT / "literature/seeds.json").read_text())["seeds"]
    results = {}
    for seed in seeds:
        report = verify_reactions(seed["reactions"])
        results[seed["id"]] = report
        actual = (report["num_positive"], report["num_positive_nondegenerate"], report["num_stable"])
        expected = (seed["expected_num_positive_nondegenerate"],) * 2 + (seed["expected_num_stable"],)
        report["seed_expected"] = dict(zip(("positive", "nondegenerate", "stable"), expected))
        report["expected_counts_match"] = actual == expected
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify-seeds", action="store_true")
    mode.add_argument("input", type=Path, nargs="?", help="JSON network or parameter set")
    args = parser.parse_args()
    if args.verify_seeds:
        results = verify_seeds()
        counts = {key: {name: report[name] for name in
                        ("num_positive", "num_positive_nondegenerate", "num_stable", "expected_counts_match")}
                  for key, report in results.items()}
        run = RUN_DIR / "seed-verification"
    else:
        data = json.loads(args.input.read_text())
        if "reactions" in data:
            report = verify_reactions(data["reactions"])
        elif "parameters21" in data:
            report = verify_parameters(data["parameters21"])
        else:
            report = verify_parameters(data["parameters15"], normalized=True,
                                       normalization=data.get("normalization"))
        results = report
        counts = {key: report[key] for key in ("num_positive", "num_positive_nondegenerate", "num_stable")}
        run = RUN_DIR / "verification"
    write_json(run / "results.json", results)
    write_manifest(run, project=PROJECT.name, track="inverse exact verification", command=command_line(),
                   seed=None, summary=counts)
    print(json.dumps(counts, indent=2), flush=True)
    if args.verify_seeds and not all(report["expected_counts_match"] for report in results.values()):
        raise SystemExit("Seed fixture count mismatch; see the exact certificates in results.json")


if __name__ == "__main__":
    main()
