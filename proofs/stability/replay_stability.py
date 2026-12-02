"""Replay the exact lower bounds and the escape-regime control for exact."""

import json
from fractions import Fraction
from pathlib import Path
import shlex
import sys

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
import sympy as sp

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
LAB = PROJECT
sys.path.insert(0, str(PROJECT / "search/inverse"))
from verify_witness import verify_reactions, write_json


def reactions(triples):
    return [{"reactant": list(source), "product": list(product), "rate": str(rate)}
            for source, product, rate in triples]


def canonical(name):
    return json.loads((PROJECT / "witnesses" / f"witness_{name}.json").read_text())["reactions"]


def counts(report, reaction_list, universe):
    assert all(len(r["reactant"]) <= 2 and len(r["product"]) <= (2 if universe == 42 else 3)
               for r in reaction_list)
    assert report["stoichiometric_rank"] == 3 and report["quadratic_reactant_present"]
    assert report["num_positive"] == report["num_positive_nondegenerate"]
    for equilibrium in report["roots"]:
        hurwitz = equilibrium["det_j_sign"] < 0
        assert hurwitz == all(sign == 1 for sign in equilibrium["routh_hurwitz_signs"].values())
        assert hurwitz == (equilibrium["stability"] == "asymptotically_stable")
    return (len({tuple(r["reactant"]) for r in reaction_list}),
            sum(row[3] != "0" for row in report["parameters21"]),
            report["num_positive"], report["num_stable"])


def main():
    cone8 = canonical("cone42_m8_roots5_tristable")
    scale = 550_000
    six_sources = reactions([
        ("C", "A", 1), ("C", "AC", scale - 1), ("B", "AC", 199), ("B", "AB", 199 * (scale - 1)),
        ("A", "", 115 * scale), ("BC", "", 56), ("AC", "BC", 62), ("AC", "C", scale - 62),
        ("AC", "A", 1), ("AB", "BC", 55),
    ])
    # Integer-rate escape example of Jandhyala v3, Section 5.
    escape = reactions([
        ("AB", "", 7), ("BC", "ABC", 1), ("AC", "BC", 1), ("", "B", 1),
        ("C", "A", 1), ("A", "AC", 3), ("AB", "C", 1),
    ])
    cases = {
        "cone42_four_sources": (42, reactions([("", "AB", 1), ("", "C", 1),
                                               ("A", "", 1), ("B", "", 1), ("AC", "A", 1)]),
                                (4, 0, 1, 1)),
        "cone42_five_sources": (42, canonical("m5_sources5_roots2"), (5, 2, 2, 1)),
        "cone42_six_sources": (42, six_sources, (6, 2, 4, 2)),
        "cone42_m8": (42, cone8, (7, 2, 5, 3)),
        "cone42_three_mixed": (42, cone8 + reactions([("BC", "AC", "1/1000")]), (7, 3, 5, 3)),
        "cone42_zero_mixed": (42, canonical("zero_mixed_m12_roots3"), (7, 0, 3, 2)),
        "cone42_one_mixed": (42, canonical("one_mixed_m11_roots3"), (7, 1, 3, 2)),
        "sparse_escape": (49, escape, (6, 3, 4, 2)),
    }
    run_dir = HERE / "exact"
    results = {}
    for name, (universe, reaction_list, expected) in cases.items():
        report = verify_reactions(reaction_list)
        actual = counts(report, reaction_list, universe)
        assert actual == expected, (name, actual, expected)
        print(f"{name}: sources, cross-production terms, positive roots, stable roots = {actual}", flush=True)
        results[name] = dict(zip(("sources", "cross_production", "regular_positive", "hurwitz"), actual))
        results[name]["determinant_signs"] = [
            item["det_j_sign"] for item in sorted(
                report["roots"], key=lambda root: Fraction(root["box"][2][0]))
        ]
        a, b, c = [[sp.Rational(value) for value in row] for row in report["parameters21"]]
        quadratic = sp.Matrix([[a[3], -a[6], -a[5]], [-b[6], b[3], -b[5]], [-c[6], -c[5], c[3]]])
        results[name]["det_B"] = str(quadratic.det())
        if universe == 42:
            assert all(sum(quadratic[:, j]) <= 0 for j in range(3))
        write_json(run_dir / f"{name}.json", report)
    assert sp.Rational(results["cone42_six_sources"]["det_B"]) < 0
    assert sp.Rational(results["sparse_escape"]["det_B"]) > 0
    write_manifest(run_dir, project=PROJECT.name, track="exact exact witness replay",
                   command=shlex.join(["OPENBLAS_NUM_THREADS=2", "python3", "-B", *sys.argv]),
                   seed=None, summary={"evidence": "T2: Exact Symbolic", "witnesses": results})


if __name__ == "__main__":
    main()
