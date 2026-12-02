#!/usr/bin/env python3
"""Exact volume, controls, and sharpness replay for the cross-production table."""
from __future__ import annotations

from itertools import combinations, product
import json
from pathlib import Path
import sys

import sympy as sp

PROJECT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PROJECT / "search/inverse"))

from reaction_compression import compress, cone_slacks
from replay_boxes import replay_rational_boxes
from verify_witness import MONOMIALS, VARIABLES, verify_parameters, verify_reactions, write_json
from zero_mixed import chemical_example, signed_control, volume


BASELINE = ((12, 15, 0, 0, 2, 1, 47), (12, 15, 0, 0, 2, 1, 47), (94, 0, 0, 2, 94, 47, 47))


def one_mixed_report(rows):
    assert rows[0][3] == rows[1][3] == 0 and rows[2][3] > 0
    report = verify_parameters(rows)
    slacks = cone_slacks(rows)
    feasible42 = min(slacks) >= 0
    reactions, _ = compress(rows, universe=42 if feasible42 else 49)
    return dict(report, physical_reactions=reactions, in_42_cone=bool(feasible42),
                cone_slacks_yz_xz_xy=list(map(str, slacks)))


def save_exact(rows, label, run):
    report = one_mixed_report(rows)
    write_json(run / "exact" / f"{label}.json", dict(report, discovery=label))
    return {k: report[k] for k in ("num_positive_nondegenerate", "num_stable", "in_42_cone")}


def one_mixed_volume():
    support = tuple(sp.Poly(m, *VARIABLES).monoms()[0] for m in MONOMIALS)
    supports = [[p for j, p in enumerate(support) if j != missing] for missing in (6, 5, None)]
    volumes = {}
    for count in (1, 2, 3):
        for indices in combinations(range(3), count):
            sums = {tuple(map(sum, zip(*vertices))) for vertices in product(*(supports[i] for i in indices))}
            volumes["".join(str(i+1) for i in indices)] = volume(sums)
    mixed = sum((-1)**(3-len(key))*vol for key, vol in volumes.items())
    assert mixed == 5
    return {"bkk": int(mixed), "euclidean_minkowski_volumes": {key: str(vol) for key, vol in volumes.items()}}


def elimination():
    _, y, z = VARIABLES
    a, b, c = [sp.symbols(f"{name}0:7") for name in "abc"]
    n, d = a[0]+a[1]*y+a[2]*z, a[4]+a[5]*y+a[6]*z
    f2 = sp.expand((b[0]+b[2]*z-b[4]*y-b[6]*y*z)*d+(b[1]-b[5]*y)*n)
    f3 = sp.expand((c[0]+c[2]*y-c[4]*z-c[6]*y*z)*d+(c[1]+c[3]*y-c[5]*z)*n)
    result = {}
    for projected, eliminated in ((z, y), (y, z)):
        a2, a1, a0 = (sp.Poly(poly, projected) for poly in sp.Poly(f2, eliminated).all_coeffs())
        b2, b1, b0 = (sp.Poly(poly, projected) for poly in sp.Poly(f3, eliminated).all_coeffs())
        u, v, w = a2*b0-a0*b2, a2*b1-a1*b2, a1*b0-a0*b1
        terms = u*u, v*w
        leading_terms = max(p.degree() for p in terms)
        for power in range(leading_terms, -1, -1):
            coefficient = sp.factor(terms[0].nth(power)-terms[1].nth(power))
            if coefficient != 0:
                break
        assert power == 6
        base = sp.expand(a[5]*n-a[1]*d) if projected == z else sp.expand(a[6]*n-a[2]*d)
        assert base.free_symbols.isdisjoint({eliminated}) and sp.degree(base, projected) == 1
        if projected == z:
            expected = (-(a[1]*a[6]-a[2]*a[5])*(a[5]*b[6]*c[5]+a[6]*b[5]*c[6]+a[6]*b[6]*c[3]) *
                        (a[2]*b[6]*c[5]+a[6]*b[2]*c[6]+a[6]*b[6]*c[4]))
            assert sp.expand(coefficient-expected) == 0
        result[str(projected)] = {"generic_degree": power, "base_point_factor": str(base),
                                  "base_point_removed_degree": power-1, "leading_coefficient": str(coefficient)}
    return {"cleared_equations": [str(f2), str(f3)], "bidegrees_y_z": [[2, 2], [2, 2]], "projections": result}


def one_mixed_unsigned():
    old = signed_control()
    f1, f2, f3 = map(sp.sympify, old["ode"])
    x, y, z = VARIABLES
    field = sp.Matrix([f1, f2, f3+f2])
    assert sp.Poly(field[0], *VARIABLES).coeff_monomial(y*z) == 0
    assert sp.Poly(field[1], *VARIABLES).coeff_monomial(x*z) == 0
    assert sp.Poly(field[2], *VARIABLES).coeff_monomial(x*y) > 0
    jacobian = field.jacobian(VARIABLES)
    dets = []
    for root in old["roots"]:
        points = dict(zip(VARIABLES, map(sp.Rational, root)))
        assert list(field.subs(points)) == [0, 0, 0]
        dets.append(str(jacobian.subs(points).det()))
    # Adding row two to row three preserves all common zeros and determinants.
    assert len(old["roots"]) == 5 and dets == old["det_j"]
    return dict(old, ode=list(map(str, field)), active_mixed_coefficients=["0", "0", "4"])


def check_cross_production(reactions, *, terms, restricted):
    if restricted:
        assert all(len(reaction["product"]) <= 2 for reaction in reactions)
    report = verify_reactions(reactions)
    assert report["num_positive"] == report["num_positive_nondegenerate"] == 5
    assert report["num_stable"] == 3
    active = sum(1 for row in report["parameters21"] if sp.Rational(row[3]) > 0)
    assert active == terms
    return {"active_mixed_terms": active, "num_positive_nondegenerate": 5, "num_stable": 3}


def exact_transition():
    zero = chemical_example()
    t = sp.Symbol("t")
    assert sp.cancel((1+t)*(12+15*t-2*t-t*t-47*t*(1+t*t/47)/(1+t))) == -2*t**3+12*t**2-22*t+12
    one = one_mixed_report(BASELINE)
    assert one["num_positive"] == one["num_positive_nondegenerate"] == 3
    assert one["num_stable"] == 2 and one["in_42_cone"]
    assert replay_rational_boxes(one["physical_reactions"], one["roots"]) == 3

    witnesses = PROJECT / "witnesses"
    one_file = witnesses / "witness_one_mixed_m11_roots3.json"
    assert one["ode"] == json.loads(one_file.read_text())["ode"]
    full_file = witnesses / "witness_m8_sources7_roots5_tristable.json"
    restricted_file = witnesses / "witness_cone42_m8_roots5_tristable.json"
    restricted = json.loads(restricted_file.read_text())["reactions"]
    assert len(restricted) == 8
    check_cross_production(json.loads(full_file.read_text())["reactions"], terms=2, restricted=False)
    two = check_cross_production(restricted, terms=2, restricted=True)

    extra = {"reactant": ["B", "C"], "product": ["A", "B"], "rate": "1/1000"}
    assert all((r["reactant"], r["product"]) != (extra["reactant"], extra["product"]) for r in restricted)
    three = check_cross_production([*restricted, extra], terms=3, restricted=True)
    return {"in_49_and_42": {0: zero["num_positive_nondegenerate"], 1: one["num_positive_nondegenerate"],
                             2: two["num_positive_nondegenerate"], 3: three["num_positive_nondegenerate"]},
            "one_mixed_witness": {"num_positive_nondegenerate": one["num_positive_nondegenerate"],
                                  "num_stable": one["num_stable"], "in_42_cone": one["in_42_cone"],
                                  "reactions": len(one["physical_reactions"]),
                                  "file": str(one_file.relative_to(PROJECT))},
            "three_mixed_witness": dict(three, base=str(restricted_file.relative_to(PROJECT)),
                                        added_reaction=extra)}


def main():
    summary = {"proof": "proofs/algebraic/one_mixed_analysis.md", "transition": exact_transition(),
               "witness_and_algebra_evidence": "T2: Exact Symbolic",
               "exact_algebra": one_mixed_volume(), "elimination": elimination(),
               "unsigned_control": one_mixed_unsigned()}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
