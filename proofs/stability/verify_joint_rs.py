"""Replay the exact U42 joint count witnesses using rational arithmetic."""

import argparse
import json
from pathlib import Path
import shlex
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
if str(PROJECT) not in sys.path:
    sys.path.insert(0, str(PROJECT))

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
import sympy as sp

LAB = PROJECT
ARCHIVE = HERE / "joint_rs_witnesses.json"

sys.path.insert(0, str(PROJECT / "search/inverse"))
from verify_witness import (VARIABLES, lift_reactions, coefficients_from_field,
                            reaction_polynomials, verify_reactions, write_json)

x, y, z = VARIABLES
Q = sp.Rational
EXPECTED = {
    "0,0": (0, 0, 0), "0,1": (0, 1, 1),
    "1,0": (1, 0, 1), "1,1": (1, 1, 1),
    "2,1": (2, 1, 2), "2,2": (2, 2, 3),
    "3,1": (3, 1, 3), "3,2": (3, 2, 3),
    "4,2": (4, 2, 4), "5,3": (5, 3, 5),
}


def reaction(source, product, rate):
    return {"reactant": list(source), "product": list(product), "rate": str(rate)}


def explicit(fields):
    """Match each cross-production to its compensated losses, source by source."""
    polynomials = tuple(sp.Poly(eq, *VARIABLES, domain=sp.QQ) for eq in fields)
    scale = sp.ilcm(*[v.q for equation in polynomials for v in equation.coeffs()])
    polynomials = tuple(eq * scale for eq in polynomials)
    basis = lift_reactions(coefficients_from_field(polynomials))
    rates = {("".join(r["reactant"]), "".join(r["product"])): Q(r["rate"]) for r in basis}
    for source in ("AB", "AC", "BC"):
        excess = rates.pop((source, "ABC"), 0)
        for removed in source:
            retained = source.replace(removed, "")
            removed_rate = rates.get((source, retained), 0)
            used = min(excess, removed_rate)
            if used:
                swapped = "".join(sorted(set("ABC") - {removed}))
                rates[source, swapped] = used
                rates[source, retained] -= used
                excess -= used
        assert excess == 0
    reactions = [reaction(a, b, k) for (a, b), k in sorted(rates.items()) if k]
    assert reaction_polynomials(reactions) == polynomials
    return reactions


def singular_field(attractor):
    if attractor:
        d, p = Q(1, 4), Q(9, 4)
        f3 = Q(4, 5) + Q(9, 40)*y - Q(1, 10)*z - Q(11, 10)*y*z
    else:
        d, p = Q(5, 2), Q(159, 20)
        f3 = Q(21, 100) + Q(2019, 2000)*y + x*y/800 - Q(7, 5)*z - y*z
    f2 = x*z - y - y*z
    sum13 = 1 + (p-z)*y - (d+z)*x
    return (sum13-f3, f2, f3), 2*z**2 + (d+1-p)*z + d


def unstable_examples(three):
    if three:
        f1 = 2*y*z + Q(5, 4)*y - x*z - x*y - x/4
        f2 = x*z - y - y*z
        total = 25 + 24*x + 32*y - 55*z
    else:
        f1 = 2*y*z - x*z - x*y - x
        f2 = x*z - y*z
        total = 3*y - x - z
    return f1, f2, total - f1 - f2


def inputs():
    minimal = json.loads((PROJECT / "search/m7_u42_four/minimal_r1_r3.json").read_text())
    four_path = PROJECT / "witnesses/witness_cone42_m7_roots4.json"
    if not four_path.exists():
        four_path = PROJECT / "search/m7_u42_four/witness_cone42_m7_roots4.json"
    four = json.loads(four_path.read_text())

    def archived(name):
        return json.loads((PROJECT / "witnesses" / f"witness_{name}.json").read_text())["reactions"]

    return {
        "0,0": [reaction(a, b, 1) for a, b in (("A", ""), ("B", ""), ("C", ""), ("AB", "B"))],
        "0,1": explicit(singular_field(True)[0]),
        "1,0": explicit(unstable_examples(False)),
        "1,1": minimal["r1"]["reactions"],
        "2,1": archived("m5_sources5_roots2"),
        "2,2": explicit(singular_field(False)[0]),
        "3,1": explicit(unstable_examples(True)),
        "3,2": minimal["r3"]["reactions"],
        "4,2": four["reactions"],
        "5,3": archived("cone42_m8_roots5_tristable"),
    }


def center_jet(field, point):
    """Solve the invariance equation through degree three in physical time."""
    f = sp.Matrix(field)
    j = f.jacobian(VARIABLES).subs(dict(zip(VARIABLES, point)))
    a1, a2, a3 = j.charpoly().all_coeffs()[1:]
    assert a1 > 0 and a2 > 0 and a3 == 0 and j[:2, :2].det() > 0
    t = sp.Dummy("t")
    tangent = -j[:2, :2].inv() * j[:2, 2]
    assert j * tangent.col_join(sp.ones(1, 1)) == sp.zeros(3, 1)
    graph = sp.Matrix(point[:2]) + tangent*t
    transverse = j[:2, :2] - tangent*j[2, :2]
    assert transverse.det() == a2 and transverse.trace() == -a1

    def on_graph(curve):
        return f.subs({x: curve[0], y: curve[1], z: point[2] + t}, simultaneous=True)

    for degree in (2, 3):
        values = on_graph(graph)
        defect = values[:2, 0] - graph.diff(t)*values[2]
        residual = defect.applyfunc(lambda entry: sp.expand(entry).coeff(t, degree))
        graph -= transverse.inv() * residual * t**degree
    values = on_graph(graph)
    defect = values[:2, 0] - graph.diff(t)*values[2]
    assert all(sp.expand(entry).coeff(t, degree) == 0
               for entry in defect for degree in range(4))
    coefficients = [sp.expand(values[2]).coeff(t, degree) for degree in range(1, 4)]
    assert coefficients[:2] == [0, 0] and coefficients[2] != 0
    return a1, a2, coefficients


def singular_certificate(key, field, report):
    attractor = key == "0,1"
    expected, d = singular_field(attractor)
    scale = sp.cancel(field[1] / expected[1])
    assert scale.is_Integer and scale > 0
    assert all(sp.expand(f/scale - e) == 0 for f, e in zip(field, expected))
    assert sp.discriminant(d, z) < 0 and d.coeff(z, 2) > 0
    lift = ((1+z)/d, z/d)
    # f2/z fixes x=(1+z)y/z. Substitution into f1+f3 gives 1-Dy/z.
    assert sp.cancel(expected[1].subs(x, (1+z)*y/z)) == 0
    assert sp.cancel((expected[0]+expected[2]).subs(x, (1+z)*y/z) - (1-d*y/z)) == 0
    block = sp.Matrix([expected[0]+expected[2], expected[1]]).jacobian((x, y))
    assert sp.expand(block.det() - d) == 0
    g = sp.cancel(expected[2].subs(dict(zip((x, y), lift)), simultaneous=True))
    numerator = sp.Poly(sp.cancel((d if attractor else d**2)*g), z, domain=sp.QQ)
    target = -(z-1)**3 / 5 if attractor else -(z-1)**3*(2240*z**2-2784*z+525)/400
    assert numerator.as_expr() == sp.expand(target)
    squarefree = numerator.sqf_part()
    assert squarefree.count_roots(0, sp.oo) == (1 if attractor else 3)
    point = tuple(sp.cancel(v.subs(z, 1)) for v in lift) + (sp.S.One,)
    assert sum(row["det_j_sign"] == 0 for row in report["roots"]) == 1
    singular = next(row for row in report["roots"] if row["det_j_sign"] == 0)
    assert all(Q(lo) <= v <= Q(hi) for (lo, hi), v in zip(singular["box"], point))
    if not attractor:
        other = squarefree.exquo(sp.Poly(z-1, z, domain=sp.QQ))
        assert [other.count_roots(*bounds) for bounds in [(0, 1), (1, 2)]] == [1, 1]
        regular = [row for row in report["roots"] if row["det_j_sign"] != 0]
        assert all(all(sign == 1 for sign in row["routh_hurwitz_signs"].values()) for row in regular)
        boxes = sorted(tuple(map(Q, row["box"][2])) for row in regular)
        assert len(boxes) == 2
        assert 0 < boxes[0][0] <= boxes[0][1] < 1 < boxes[1][0] <= boxes[1][1] < 2
    a1, a2, coefficients = center_jet(field, point)
    cubic = coefficients[2]
    assert cubic / scale == (Q(-10, 213) if attractor else Q(1900, 236339))
    degree = sp.sign(sp.cancel(g / (z-1)**3).subs(z, 1))
    assert degree == sp.sign(cubic)
    return {
        "rate_scale": str(scale), "D": str(d), "scalar_factor": str(sp.factor(target)),
        "scalar_multiplier": "D" if attractor else "D**2",
        "coordinate_lift": [str(v) for v in lift],
        "point": list(map(str, point)), "multiplicity": 3,
        "transverse_quadratic_coefficients": ["1", str(a1), str(a2)],
        "physical_center_coefficients": list(map(str, coefficients)),
        "local_degree": int(degree),
        "stability": "asymptotically_stable" if attractor else "unstable",
    }


def certify(key, reactions):
    assert all(0 <= len(r["reactant"]) <= 2 and len(r["product"]) <= 2
               and r["reactant"] != r["product"] and Q(r["rate"]).is_Integer
               and Q(r["rate"]) > 0 for r in reactions)
    assert len({(tuple(r["reactant"]), tuple(r["product"])) for r in reactions}) == len(reactions)
    report = verify_reactions(reactions)
    assert report["stoichiometric_rank"] == 3 and report["quadratic_reactant_present"]
    assert not report["positive_loci"]
    field = tuple(p.as_expr() for p in reaction_polynomials(reactions))
    singular = None
    if key in {"0,1", "2,2"}:
        singular = singular_certificate(key, field, report)
    roots = [{k: root[k] for k in ("box", "eliminant_factor", "t_interval",
                                   "coordinate_polynomials", "det_j_interval",
                                   "det_j_sign", "routh_hurwitz_signs", "stability")}
             for root in report["roots"]]
    for root in roots:
        if root["det_j_sign"] == 0:
            assert singular is not None
            root["stability"] = singular["stability"]
        elif root["det_j_sign"] < 0:
            assert all(v == 1 for v in root["routh_hurwitz_signs"].values())
        else:
            assert root["routh_hurwitz_signs"]["a3"] == -1
            assert root["stability"] == "unstable"
    r = report["num_positive_nondegenerate"]
    s = sum(root["stability"] == "asymptotically_stable" for root in roots)
    total = report["num_positive"]
    assert (r, s, total) == EXPECTED[key], (key, r, s, total)
    return {"r": r, "s": s, "total_positive": total, "reaction_count": len(reactions),
            "rank": report["stoichiometric_rank"], "reactions": reactions,
            "physical_field": list(map(str, field)), "roots": roots,
            **({"singular_certificate": singular} if singular else {})}


def replay_minimality(*, read_only=False):
    import subprocess
    m6_script = PROJECT / "search/m7_u42_four/m6_s6_exclude.py"
    m7_script = PROJECT / "search/algebraic/m7_s7_close46.py"
    subprocess.run([sys.executable, "-B", str(m6_script), "--replay"], check=True)
    m7_command = [sys.executable, "-B", str(m7_script), "--replay"]
    if read_only:
        m7_command.append("--no-report")
    subprocess.run(m7_command, check=True)
    results = {"m6_exclusion": "passed", "m7_closure": "passed"}
    print(json.dumps(results, indent=2), flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the witness archive")
    parser.add_argument("--minimality", action="store_true", help="also replay the exact lower bounds")
    parser.add_argument("--read-only", action="store_true", help="verify without writing replay reports or a manifest")
    args = parser.parse_args()
    saved = None if args.write else json.loads(ARCHIVE.read_text())
    reactions = inputs() if args.write else {k: v["reactions"] for k, v in saved["witnesses"].items()}
    assert set(reactions) == set(EXPECTED)
    results = {}
    for key, case in reactions.items():
        results[key] = certify(key, case)
        print(f"{key}: {results[key]['total_positive']} total positive equilibria, "
              f"{len(case)} reactions", flush=True)
    for key, size in {"1,1": 4, "3,2": 6, "5,3": 8}.items():
        assert results[key]["reaction_count"] == size
    payload = {"evidence": "T2: Exact Symbolic", "universe": 42, "witnesses": results}
    if args.write:
        write_json(ARCHIVE, payload)
    else:
        assert saved == payload
    summary = {"evidence": payload["evidence"], "universe": 42, "counts": EXPECTED}
    if args.minimality:
        summary["minimality"] = replay_minimality(read_only=args.read_only)
    if not args.read_only:
        write_manifest(HERE / "joint_rs_exact", project=PROJECT.name, seed=None,
                       track="joint (r,s) exact witness replay",
                       command=shlex.join(["OPENBLAS_NUM_THREADS=2", "python3", "-B", *sys.argv]),
                       summary=summary)


if __name__ == "__main__":
    main()
