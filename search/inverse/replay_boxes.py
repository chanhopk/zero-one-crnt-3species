#!/usr/bin/env python3
"""Independently replay seed counts by direct substitutions and Sturm counts.

Seed counts use direct rational substitutions and Sturm sign tests. Candidate
counts use fiberwise gcds over number fields, with exact Fraction substitution
for any rational equilibrium. This script is independent of the main verifier.
"""

from __future__ import annotations

import json
from fractions import Fraction
from math import prod
from pathlib import Path
import shlex
import sys

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
import sympy as s


PROJECT = Path(__file__).resolve().parents[2]
RUN = PROJECT / "experiments/runs/inverse/independent-replay"
x, y, z = VARIABLES = s.symbols("x y z")
SPECIES = "ABC"


def mass_action(reactions):
    field = s.zeros(3, 1)
    for item in reactions:
        reactants, products = set(item["reactant"]), set(item["product"])
        monomial = s.prod(variable for species, variable in zip(SPECIES, VARIABLES) if species in reactants)
        rates = s.Rational(item["rate"]) * monomial
        field += rates * s.Matrix([int(i in products) - int(i in reactants) for i in SPECIES])
    return field.applyfunc(s.expand)


def reconstructed_coordinates(seed_id):
    if seed_id == "seed_01_cell_fate":
        # f1-f3 gives x = 2yz/(y+1), then f2 gives z as a function of y.
        z_value = 119*(y+1)/(512*y*(3*y+1))
        return y, (2*y*z_value/(y+1), y, z_value), 0
    if seed_id == "seed_02_exceptional_A":
        # f2 gives x as a multiple of y, then f1 solves linearly for y.
        # At z=235/107, the coefficient of y vanishes and the source does not.
        y_value = 109*z**2/(128*(235-107*z))
        return z, (y_value*(1+235/(128*z)), y_value, z), 2
    if seed_id == "seed_03_exceptional_B":
        # f1 fixes x/z, and f3/z then solves linearly for z.
        ratio = y + s.Rational(555, 1024)
        z_value = y - y/ratio
        return y, (ratio*z_value, y, z_value), 1
    raise ValueError(f"Missing independent elimination for {seed_id}")


def poly_sign_at_root(poly, factor, interval):
    value = poly.rem(factor)
    if value.is_zero:
        return 0
    lo, hi = interval
    while lo != hi and value.count_roots(lo, hi):
        lo, hi = factor.refine_root(lo, hi, eps=(hi-lo)/8)
    return int(s.sign(value.eval((lo+hi)/2)))


def rational_sign_at_root(expression, variable, factor, interval):
    top, bottom = s.cancel(expression).as_numer_denom()
    den_sign = poly_sign_at_root(s.Poly(bottom, variable), factor, interval)
    if den_sign == 0:
        return None
    return den_sign * poly_sign_at_root(s.Poly(top, variable), factor, interval)


def stability_polynomials(field):
    jacobian = field.jacobian(VARIABLES)
    a1 = -jacobian.trace()
    a2 = sum(jacobian.extract(pair, pair).det() for pair in ((0, 1), (0, 2), (1, 2)))
    a3 = -jacobian.det()
    return a1, a2, a3, a1*a2-a3


def replay_seed(seed):
    field = mass_action(seed["reactions"])
    variable, coords, remaining = reconstructed_coordinates(seed["id"])
    substitution = dict(zip(VARIABLES, coords))
    substituted = field.subs(substitution, simultaneous=True).applyfunc(s.cancel)
    assert all(value in (0, substituted[remaining]) for value in substituted)
    numerator = s.Poly(substituted[remaining].as_numer_denom()[0], variable, domain=s.QQ)
    # Only positive parameter values can lift to the positive orthant.
    conditions = [s.cancel(v.subs(substitution, simultaneous=True)) for v in stability_polynomials(field)]
    roots = []
    for factor, _ in numerator.factor_list()[1]:
        for interval, _ in factor.intervals(eps=s.Rational(1, 10**16)):
            coordinate_signs = [rational_sign_at_root(coord, variable, factor, interval) for coord in coords]
            if coordinate_signs != [1, 1, 1]:
                continue
            assert all(rational_sign_at_root(value, variable, factor, interval) == 0
                       for value in substituted)
            signs = [rational_sign_at_root(v, variable, factor, interval) for v in conditions]
            assert all(sign is not None for sign in signs)
            roots.append({"interval": list(map(str, interval)), "det_j_sign": -signs[2],
                          "stable": signs == [1, 1, 1, 1]})
    count = sum(root["det_j_sign"] != 0 for root in roots)
    stable = sum(root["stable"] for root in roots)
    assert len(roots) == count == seed["expected_num_positive_nondegenerate"]
    assert stable == seed["expected_num_stable"]
    return {"positive": len(roots), "nondegenerate": count, "stable": stable,
            "parameter": str(variable), "sturm_polynomial": str(numerator.as_expr()), "roots": roots}


def fiber_lift(reduced, factor):
    """Solve the projected fiber by univariate gcd in QQ[z]/(factor)."""
    if factor.degree() == 1:
        alpha = -factor.nth(0)/factor.nth(1)
        domain = s.QQ
    else:
        alpha = s.CRootOf(factor.as_expr(), 0)
        domain = s.QQ.algebraic_field(alpha)
    specialized = [s.Poly(eq.subs(z, alpha), y, domain=domain) for eq in reduced]
    common = s.gcd(*specialized)
    if common.degree() == 0:
        return None
    if common.degree() != 1:
        raise ArithmeticError("Replay expects a single y-value in each retained z-fiber")
    value = -common.rep.nth(0)/common.rep.nth(1)
    if domain == s.QQ:
        return domain.to_sympy(value)
    return s.Poly.from_list(value.to_list(), z, domain=s.QQ).as_expr()


def replay_rational_boxes(reactions, roots):
    """Substitute point boxes directly into reactions using only Fraction."""
    rational_boxes = [root for root in roots if all(lo == hi for lo, hi in root["box"])]
    points = {tuple(Fraction(lo) for lo, _ in root["box"]) for root in rational_boxes}
    assert len(points) == len(rational_boxes)
    for root in rational_boxes:
        point = dict(zip(SPECIES, (Fraction(lo) for lo, _ in root["box"])))
        assert min(point.values()) > 0
        residual = [0, 0, 0]
        jacobian = [[0]*3 for _ in SPECIES]
        for reaction in reactions:
            reactants, products = reaction["reactant"], reaction["product"]
            rate = Fraction(reaction["rate"]) * prod(point[s] for s in reactants)
            for i, species in enumerate(SPECIES):
                delta = int(species in products) - int(species in reactants)
                residual[i] += delta * rate
                for j, variable in enumerate(SPECIES):
                    if variable in reactants:
                        jacobian[i][j] += delta * rate / point[variable]
        (a, b, c), (d, e, f), (g, h, i) = jacobian
        determinant = a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
        a1, a2, a3 = -(a+e+i), a*e-b*d+a*i-c*g+e*i-f*h, -determinant
        assert residual == [0, 0, 0]
        assert [determinant]*2 == list(map(Fraction, root["det_j_interval"]))
        assert (min(a1, a2, a3, a1*a2-a3) > 0) == (root["stability"] == "asymptotically_stable")
    return len(points)


def replay_candidate(path):
    claim = json.loads(path.read_text())
    reactions = claim["basis_reactions"]
    assert len(reactions) <= 21 and any(len(r["reactant"]) == 2 for r in reactions)
    for r in reactions:
        reactants, products = r["reactant"], r["product"]
        assert set(reactants + products) <= set(SPECIES)
        assert len(set(reactants)) == len(reactants) <= 2
        assert len(set(products)) == len(products)
        assert len(set(reactants) ^ set(products)) == 1 and Fraction(r["rate"]) > 0
    field = mass_action(reactions)
    assert list(field) == [s.sympify(eq) for eq in claim["ode"]]
    numerator, denominator = field[0].subs(x, 0), -field[0].diff(x)
    assert all(coefficient > 0 for coefficient in s.Poly(denominator, y, z).coeffs())
    x_lift = numerator/denominator
    reduced = [s.expand(denominator*eq.subs(x, 0) + numerator*eq.diff(x)) for eq in field[1:]]
    eliminant = s.Poly(s.resultant(*reduced, y), z, domain=s.QQ)
    assert not eliminant.is_zero
    signs_at_roots = []
    for factor, _ in eliminant.factor_list()[1]:
        intervals = [interval for interval, _ in factor.intervals(eps=s.Rational(1, 10**16))
                     if poly_sign_at_root(s.Poly(z, z), factor, interval) > 0]
        if not intervals:
            continue
        y_lift = fiber_lift(reduced, factor)
        if y_lift is None:
            continue
        intervals = [interval for interval in intervals
                     if rational_sign_at_root(y_lift, z, factor, interval) == 1]
        if not intervals:
            continue
        coords = (s.cancel(x_lift.subs(y, y_lift)), y_lift, z)
        sub = dict(zip(VARIABLES, coords))
        equations = [s.cancel(eq.subs(sub, simultaneous=True)) for eq in field]
        tests = [s.cancel(eq.subs(sub, simultaneous=True)) for eq in stability_polynomials(field)]
        for interval in intervals:
            if not all(rational_sign_at_root(coord, z, factor, interval) == 1 for coord in coords):
                continue
            assert all(rational_sign_at_root(eq, z, factor, interval) == 0 for eq in equations)
            signs = [rational_sign_at_root(test, z, factor, interval) for test in tests]
            assert all(sign is not None for sign in signs)
            signs_at_roots.append(signs)
    counts = {"positive": len(signs_at_roots), "nondegenerate": sum(signs[2] != 0 for signs in signs_at_roots),
              "stable": sum(signs == [1, 1, 1, 1] for signs in signs_at_roots)}
    assert list(counts.values()) == [claim[key] for key in ("num_positive", "num_positive_nondegenerate", "num_stable")]
    return dict(counts, resultant_degree=eliminant.degree(), basis_reactions=len(reactions),
                rational_boxes_replayed=replay_rational_boxes(reactions, claim["roots"]))


def replay_farkas(search_summary):
    counts = {}

    def terms(point, equation):
        main = point[equation]
        a, b = (point[i] for i in range(3) if i != equation)
        return (1, a, b, a*b, -main, -main*a, -main*b)

    for name, case in search_summary["cases"].items():
        certificates = case["farkas_certificates"]
        for item in certificates:
            active = [i for i in range(7) if case["reaction_universe"] == 49 or i != 3]
            assert active == item["active_coefficient_indices"]
            points = [tuple(map(Fraction, p)) for p in item["points"]]
            assert points[0] == (1, 1, 1) and len(points) == case["target_roots"]
            assert item["rhs"] == [1, 1] + [0]*(len(points)-1)
            rows = [[int(i < 4) for i in active], [int(i >= 4) for i in active]]
            for point in points[1:]:
                monomials = terms(point, item["equation"] - 1)
                row = [Fraction(monomials[i]) for i in active]
                scale = max(map(abs, row))
                rows.append([value/scale for value in row])
            assert rows == [list(map(Fraction, row)) for row in item["matrix"]]
            multipliers = list(map(Fraction, item["lambda"]))
            products = [sum(a*b for a, b in zip(column, multipliers, strict=True)) for column in zip(*rows)]
            assert min(products) >= 0 and products == list(map(Fraction, item["a_transpose_lambda"]))
            assert multipliers[0] + multipliers[1] == Fraction(item["b_dot_lambda"]) < 0
        counts[name] = len(certificates)
    return counts


def main():
    fixtures = json.loads((PROJECT / "literature/seeds.json").read_text())["seeds"]
    reports = {seed["id"]: replay_seed(seed) for seed in fixtures}
    RUN.mkdir(parents=True, exist_ok=True)
    counts = {key: {k: res[k] for k in ("positive", "nondegenerate", "stable")} for key, res in reports.items()}
    candidates = {path.name: replay_candidate(path) for path in sorted(Path(__file__).with_name("candidates").glob("*.json"))}
    search = RUN.parent / "summary.json"
    certificates = replay_farkas(json.loads(search.read_text())) if search.exists() else {}
    results = {"seeds": reports, "candidates": candidates, "farkas_certificates_replayed": certificates}
    (RUN / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    counts = {"seeds": counts, "candidates": len(candidates), "farkas_certificates_replayed": certificates}
    command = shlex.join(["OPENBLAS_NUM_THREADS=2", "python3", "-B", *sys.argv])
    write_manifest(RUN, project=PROJECT.name, track="inverse independent Sturm replay", command=command,
                   seed=None, summary=counts)
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
