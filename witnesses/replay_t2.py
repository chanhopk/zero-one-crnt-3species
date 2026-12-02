"""Replay canonical witness claims and the exact computations used in the bounds."""

import argparse
from contextlib import redirect_stdout
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))
for relative in ("search/inverse", "search/numerical", "proofs/algebraic"):
    sys.path.insert(0, str(PROJECT / relative))

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
from verify_witness import verify_reactions, write_json


EXPECTED = {
    "witness_m5_sources5_roots2": (5, 5, 2, 1),
    "witness_m7_sources6_roots4": (7, 6, 4, 2),
    "witness_cone42_m7_roots4": (7, 6, 4, 2),
    "witness_m8_sources7_roots5_tristable": (8, 7, 5, 3),
    "witness_cone42_m8_roots5_tristable": (8, 7, 5, 3),
    "witness_cone42_m11_roots5_tristable": (11, 7, 5, 3),
    "witness_zero_mixed_m12_roots3": (12, 7, 3, 2),
    "witness_one_mixed_m11_roots3": (11, 7, 3, 2),
}


def replay_witness(path):
    data = json.loads(path.read_text())
    witness_id = data["id"]
    assert path.stem == witness_id and data["verification_tiers"] == ["T1", "T2"]
    reactions = data["reactions"]
    pairs = {(tuple(sorted(r["reactant"])), tuple(sorted(r["product"]))) for r in reactions}
    assert len(pairs) == len(reactions) == data["reaction_count"]
    assert all(reactant != product and len(reactant) <= 2 for reactant, product in pairs)
    assert all(Fraction(r["rate"]) > 0 for r in reactions)
    assert data["universe"] in (42, 49)
    if data["universe"] == 42:
        assert all(len(product) <= 2 for _, product in pairs)
    exact = verify_reactions(reactions)
    assert exact["num_positive"] == exact["num_positive_nondegenerate"]
    counts = (len(reactions), len({pair[0] for pair in pairs}), exact["num_positive"], exact["num_stable"])
    keys = ("reaction_count", "source_count", "num_positive_nondegenerate", "num_stable")
    assert counts == EXPECTED[witness_id] == tuple(data[k] for k in keys)
    assert exact["num_positive"] == data["num_positive"] and exact["stoichiometric_rank"] == 3
    assert exact["ode"] == data["ode"] and exact["parameters21"] == data["parameters21"]
    assert sum(Fraction(row[3]) > 0 for row in exact["parameters21"]) == data["active_mixed_terms"]
    for expected, actual in zip(data["roots"], exact["roots"], strict=True):
        for expected_interval, actual_interval in zip(expected["box"], actual["box"], strict=True):
            left, right = map(Fraction, expected_interval)
            low, high = map(Fraction, actual_interval)
            assert 0 < max(left, low) <= min(right, high)
        assert expected["det_j_sign"] == actual["det_j_sign"]
        assert expected["routh_hurwitz_signs"] == actual["routh_hurwitz_signs"]
        assert expected["stability"] == actual["stability"]
    print(f"T2 {witness_id}: {counts[2]} positive nondegenerate, {counts[3]} stable", flush=True)
    return dict(zip(keys, counts))


def replay_bounds(run, canonical):
    import phase2c_strict_five as five
    import zero_mixed as zero
    import one_mixed_verify as one

    # Route the existing computational proof's output to the replay directory.
    five.OUTPUT = run
    with (run / "five_source.log").open("w") as log, redirect_stdout(log):
        five.main()
    five_check = json.loads((run / "strict_five_bound.json").read_text())
    assert five_check["upper_bound"] == five_check["all_five_sources"]["upper_bound"] == 2
    print("T2 five-source bound: 16,807 reaction assignments and 48 generic orders checked", flush=True)

    # The exact routines are reusable independently of the historical LP searches.
    assert zero.mixed_volume()["bkk"] == one.one_mixed_volume()["bkk"] == 5
    assert zero.symbolic_elimination()["degree_after_removing_base_point_factor"] == 5
    assert all(p["base_point_removed_degree"] == 5 for p in one.elimination()["projections"].values())
    assert zero.signed_control()["num_positive_nondegenerate"] == 5
    assert one.one_mixed_unsigned()["num_positive_nondegenerate"] == 5
    assert len(zero.exterior_controls()) == 2
    assert zero.chemical_example()["ode"] == canonical["witness_zero_mixed_m12_roots3"]["ode"]
    one.save_exact(one.BASELINE, "one_mixed_proof_check", run)
    one_check = json.loads((run / "exact/one_mixed_proof_check.json").read_text())
    assert one_check["ode"] == canonical["witness_one_mixed_m11_roots3"]["ode"]
    three = one.exact_transition()["three_mixed_witness"]
    print("T2 cross-production bounds: mixed volumes, elimination, controls, sharpness checked", flush=True)
    print(f"T2 three-mixed perturbation: {three['num_positive_nondegenerate']} positive nondegenerate, "
          f"{three['num_stable']} stable", flush=True)

    close46_script = PROJECT / "search/algebraic/m7_s7_close46.py"
    subprocess.run([sys.executable, "-B", str(close46_script), "--replay", "--no-report"], check=True)
    print("T2 seven-reaction closure replay: all 46 final orbits excluded (m_min(5) = 8 in U49 and U42)", flush=True)

    m6_script = PROJECT / "search/m7_u42_four/m6_s6_exclude.py"
    subprocess.run([sys.executable, "-B", str(m6_script), "--replay"], check=True)
    print("T2 six-reaction exclusion replay: all 137,935 six-source orbits excluded (m_min(4) = 7 in U49 and U42)", flush=True)

    joint_script = PROJECT / "proofs/stability/verify_joint_rs.py"
    subprocess.run([sys.executable, "-B", str(joint_script), "--read-only"], check=True)
    print("T2 joint (r,s) classification replay: all 10 attainable pairs verified in U42", flush=True)
    return {"five_source_bound": 2, "zero_mixed_bkk": 5, "one_mixed_bkk": 5,
            "m6_s6_excluded_orbits": 137935, "m7_s7_closure_orbits": 46, "joint_rs_pairs": 10}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("witnesses", type=Path, nargs="*")
    parser.add_argument("--proofs", action="store_true")
    parser.add_argument("--finish", choices=("passed", "skipped", "not_requested"))
    args = parser.parse_args()
    if args.finish:
        summary = json.loads((args.run / "t2.json").read_text())
        summary["T1"] = json.loads((args.run / "t1.json").read_text())
        summary["lean_build"] = args.finish
        write_manifest(args.run, project=PROJECT.name, track="canonical reproduction",
                       command="./reproduce.sh" if args.finish == "passed" else
                       ("./reproduce.sh --skip-lean" if args.finish == "skipped" else
                        "./reproduce.sh --witness " + next(iter(summary["T2"]))),
                       seed=None, summary=summary)
        return
    verified = {path.stem: replay_witness(path) for path in args.witnesses}
    summary = {"T2": verified}
    if args.proofs:
        assert set(verified) == set(EXPECTED)
        canonical = {path.stem: json.loads(path.read_text()) for path in args.witnesses}
        summary["symbolic_proof_checks"] = replay_bounds(args.run, canonical)
    write_json(args.run / "t2.json", summary)


if __name__ == "__main__":
    main()
