"""Exact five-source bounds, with a separate check for five reactions."""

from collections import Counter
from functools import lru_cache, reduce
from itertools import permutations, product
import json
from math import gcd

import sympy as sp

from phase2c_audit import COMPLEXES, NAMES, OUTPUT, five_sources


SOURCES = (0, 1, 4, 5, 6)
CIRCUIT = (-1, 2, -1, -1, 1)
PRODUCTS = tuple(tuple(p for p in range(8) if p != r) for r in SOURCES)
CHANGES = tuple(
    {p: tuple(v-u for u, v in zip(COMPLEXES[r], COMPLEXES[p])) for p in allowed}
    for r, allowed in zip(SOURCES, PRODUCTS)
)
T = sp.Symbol("t")
GAPS = sp.symbols("d1:4", positive=True)


@lru_cache(maxsize=None)
def det(u, v, w):
    a, b, c = u
    d, e, f = v
    g, h, i = w
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


@lru_cache(maxsize=None)
def facet_ray(columns):
    a, b, c, d = columns
    values = (det(b,c,d), -det(a,c,d), det(a,b,d), -det(a,b,c))
    if not any(values) or min(values) < 0 < max(values):
        return None
    divisor = reduce(gcd, values)
    return tuple(abs(v)//divisor for v in values)


def positive_rays(products):
    columns = tuple(table[p] for table, p in zip(CHANGES, products))
    rays = set()
    for i in range(5):
        ray = facet_ray(columns[:i] + columns[i+1:])
        if ray is not None:
            rays.add(ray[:i] + (0,) + ray[i:])
    if len(rays) == 2:
        left, right = sorted(rays)
        if all(a or b for a, b in zip(left, right)):
            assert all(sum(c[i]*r for c, r in zip(columns, ray)) == 0
                       for ray in (left, right) for i in range(3))
            return left, right
    return None


def multiply_linear(poly, constant, linear):
    new = [0]*(len(poly)+1)
    for i, c in enumerate(poly):
        new[i] += c * constant
        new[i+1] += c * linear
    return new


def log_derivative_numerator(left, right):
    # Sum c_i * R_i * product_{j != i}(L_j+t R_j).
    terms = [0]*5
    for i, c in enumerate(CIRCUIT):
        term = [c * right[i]]
        for j in range(5):
            if j != i:
                term = multiply_linear(term, left[j], right[j])
        terms = [a+b for a, b in zip(terms, term)]
    return terms


def flux_monomial(values, sign):
    return sp.prod(v**abs(c) for v, c in zip(values, CIRCUIT) if c*sign > 0)


def two_root_witness(products, rays, previous):
    left, right = rays
    flux = [a+b*T for a, b in zip(left, right)]
    numerator = flux_monomial(flux, 1)
    denominator = flux_monomial(flux, -1)
    for scale in (1, 2, 3, 4, 5, 6, sp.Rational(1, 2), sp.Rational(1, 3)):
        values = [a+b*scale for a, b in zip(left, right)]
        clock = sp.ilcm(*[sp.denom(v) for v in values])
        primitive = [int(v*clock) for v in values]
        divisor = reduce(gcd, primitive)
        rates = [v//divisor for v in primitive]
        score = (max(rates), sum(rates), tuple(rates))
        if previous is not None and score >= previous[0]:
            continue
        p = sp.Poly(numerator*flux_monomial(rates, -1) -
                    denominator*flux_monomial(rates, 1), T)
        if p.is_zero:
            continue
        while p.eval(0) == 0:
            p = p.exquo(sp.Poly(T, T))
        p = p.primitive()[1]
        if p.count_roots(0, sp.oo) == 2 and p.gcd(p.diff()).degree() == 0:
            previous = (score, {
                "products": products, "rates": rates, "positive_flux_rays": rays,
                "eliminant": str(p.as_expr()), "positive_roots": 2,
                "reactions": [
                    {"reactant": tuple(s for s in "ABC" if s in NAMES[r]),
                     "product": tuple(s for s in "ABC" if s in NAMES[q]), "rate": str(k)}
                    for r, q, k in zip(SOURCES, products, rates)
                ],
            })
    return previous


def generic_order_proof():
    """Bound the logarithmic derivative for every feasible strict slope order."""
    table = five_sources()["supports"]
    assert {tuple(row["sources"]) for row in table if row["bkk_bound"] == 3} == {
        (0, singleton, 4, 5, 6) for singleton in (1, 2, 3)
    }
    assert sum(CIRCUIT) == 0 and all(
        sum(c * COMPLEXES[r][i] for r, c in zip(SOURCES, CIRCUIT)) == 0 for i in range(3)
    )
    # For a row of the grouped ODE coefficient matrix, presence of the
    # species in the source forces a negative sign. Absence forces a positive sign.
    positive_groups = [{j for j, r in enumerate(SOURCES) if COMPLEXES[r][i] == 0}
                       for i in range(3)]
    slopes = [sum(GAPS[:j]) for j in range(4)]
    cases = []
    for order in permutations(range(5)):
        position = {source: index for index, source in enumerate(order)}
        # Weighted sums of the two sign groups must have the same
        # projective slope. Their open intervals must therefore overlap.
        if not all(
            min(position[i] for i in plus) < max(position[i] for i in set(range(5))-plus)
            and min(position[i] for i in set(range(5))-plus) < max(position[i] for i in plus)
            for plus in positive_groups
        ):
            continue
        p = sp.Poly(sum(
            CIRCUIT[i] * sp.prod(T+s for j, s in enumerate(slopes) if j != k)
            for k, i in enumerate(order[:4])
        ), T)
        coefficient_signs = []
        for coefficient in p.all_coeffs():
            signs = {int(sp.sign(v)) for v in sp.Poly(coefficient, *GAPS).coeffs()}
            if signs == {-1, 1}:
                signs.add(0)
            coefficient_signs.append(sorted(signs))
        maximum_changes = max(
            sum(a != b for a, b in zip(nonzero, nonzero[1:]))
            for nonzero in ([s for s in case if s] for case in product(*coefficient_signs))
        )
        assert maximum_changes <= 1
        cases.append({"source_order": [SOURCES[i] for i in order],
                      "coefficient_signs": coefficient_signs,
                      "max_sign_changes": maximum_changes})
    assert len(cases) == 48
    return {
        "generic_order_count": len(cases), "upper_bound": 2,
        "max_sign_change_histogram": dict(Counter(c["max_sign_changes"] for c in cases)),
        "generic_orders": cases,
    }


def main():
    stats = Counter()
    witness = None
    for products in product(*PRODUCTS):
        stats["assignments"] += 1
        rays = positive_rays(products)
        if rays is None:
            continue
        stats["rank3_positive_flux"] += 1
        derivative = log_derivative_numerator(*rays)
        if not any(derivative):
            stats["identically_constant"] += 1
            continue
        signs = [(v > 0) - (v < 0) for v in derivative if v]
        changes = sum(a != b for a, b in zip(signs, signs[1:]))
        stats[f"descartes_{changes}"] += 1
        assert changes <= 1
        if changes == 1:
            witness = two_root_witness(products, rays, witness)
    assert stats["assignments"] == 7**5 and witness is not None
    data = {
        "tier": "T2",
        "representative_sources": SOURCES,
        "species_permutation_classes_with_bkk_3": 1,
        "affine_circuit": CIRCUIT,
        "enumeration_counts": dict(stats),
        "upper_bound": 2,
        "all_five_sources": generic_order_proof(),
        "witness": witness[1],
    }
    target = OUTPUT / "strict_five_bound.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    temporary.replace(target)
    message = dict(data, all_five_sources={k: v for k, v in data["all_five_sources"].items()
                                          if k != "generic_orders"})
    print(json.dumps(message), flush=True)


if __name__ == "__main__":
    main()
