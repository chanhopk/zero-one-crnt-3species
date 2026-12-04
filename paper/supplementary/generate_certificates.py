#!/usr/bin/env python3
"""Export the exact certificate archives as the two JMB supplementary tables."""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from fractions import Fraction
from io import StringIO
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMPLEXES = ("0", "A", "B", "AB", "C", "AC", "BC", "ABC")
AXES = "xyz"
NEWTON_GUARDS = ("0:coefficient_1", "2:coefficient_4", "1:coefficient_1")
BERNSTEIN_GUARDS = (
    "0:coefficient_4", "2:coefficient_1", "1:coefficient_1",
    "1:coefficient_4", "2:coefficient_4", "2:coefficient_2",
)


def unique_object(items):
    obj = {}
    for key, value in items:
        if key in obj:
            raise ValueError(f"Duplicate archive key {key}")
        obj[key] = value
    return obj


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def reactions(sources, targets):
    if len(sources) != len(targets) or any(
        not 0 <= product < 8 or source == product
        for source, product in zip(sources, targets)
    ):
        raise ValueError(f"Invalid reaction masks: {sources}, {targets}")
    return ", ".join(f"{COMPLEXES[s]} -> {COMPLEXES[p]}" for s, p in zip(sources, targets))


def test_label(key):
    if ":" not in key:
        raise ValueError(f"Unexpected certificate test: {key}")
    axis, kind = key.split(":", 1)
    if axis not in ("0", "1", "2"):
        raise ValueError(f"Unexpected projection axis: {axis}")
    for name, label in (("coefficient", "coefficient of t^"), ("newton", "Newton at t^")):
        if kind.startswith((f"{name}_", f"{name}:")):
            return f"{AXES[int(axis)]}: {label}{int(kind[len(name) + 1:])}"
    # Retain archive names for optional derived tests.
    return f"{AXES[int(axis)]}: {kind}"


def multiplier(weight, powers, variables):
    rational = Fraction(weight)
    if rational <= 0 or len(powers) != len(variables) or any(
        type(power) is not int or power < 0 for power in powers
    ):
        raise ValueError(f"Invalid certificate multiplier: {weight}, {powers}")
    factors = [v if power == 1 else f"{v}^{power}" for v, power in zip(variables, powers) if power]
    return "*".join(([str(rational)] if rational != 1 or not factors else []) + factors)


def terms(data, variables):
    return " | ".join(
        f"{test_label(key)} [{key}] × {multiplier(weight, powers, variables)}"
        for key, powers, weight in data
    )


def seven_rows(archive):
    if tuple(archive["source_order"]) != COMPLEXES[:7] or tuple(archive["axis_order"]) != ("A", "B", "C"):
        raise ValueError("Unexpected seven-reaction encoding")
    rows = []
    counts = Counter()
    for key, entry in sorted(archive["orbits"].items()):
        targets = tuple(map(int, key))
        network = reactions(range(7), targets)
        universe = 49 if 7 in targets else 42
        if entry["universe"] != universe:
            raise ValueError(f"Universe mismatch for {key}")
        certificate = entry["certificate"]
        kind = certificate["tier"]
        guards = ""
        if kind == "monomial_lp":
            proof = terms(certificate["data"], "pqr")
        elif kind == "derived_newton" and key == "1205603":
            guards = " | ".join(test_label(k) for k in NEWTON_GUARDS)
            proof = "Contradicts weak x: Newton at t^1 [0:newton_1] using the three guards"
        elif kind == "bernstein" and key == "3452071":
            guards = " | ".join(test_label(k) for k in BERNSTEIN_GUARDS)
            proof = " | ".join(f"Box {box}: {test_label(test)} [{test}]" for box, test in certificate["data"])
        else:
            raise ValueError(f"Unsupported certificate {kind} for {key}")
        counts[f"{universe}:{kind}"] += 1
        rows.append((f"m7:{key}", f"U{universe}", network, kind, guards, proof,
                     certificate.get("level", ""), certificate.get("shifts", "")))
    expected = {
        "42:derived_newton": 1, "42:monomial_lp": 4, "49:bernstein": 1, "49:monomial_lp": 40,
    }
    if counts != expected or counts != archive["counts"]:
        raise ValueError(f"Unexpected seven-reaction certificate counts: {counts}")
    return rows


def six_rows(archive):
    if archive["schema"] != 1 or archive["count_order"] != ["U49", "U42"]:
        raise ValueError("Unexpected six-reaction archive schema")
    rows = []
    seen = set()
    counts = Counter()
    cohort = {0: "omit_zero", 1: "omit_singleton", 3: "omit_pair"}
    for omitted, targets, certificate in archive["certificates"]:
        sources = tuple(s for s in range(7) if s != omitted)
        network = reactions(sources, targets)
        universe = 49 if 7 in targets else 42
        key = f"m6:{omitted}:" + "".join(map(str, targets))
        if key in seen:
            raise ValueError(f"Duplicate orbit {key}")
        seen.add(key)
        counts[cohort[omitted], universe] += 1
        rows.append((key, COMPLEXES[omitted], f"U{universe}", network,
                     "monomial_lp", terms(certificate, "pq")))
    if (len(rows), sum(count for (_, u), count in counts.items() if u == 42)) != (151, 43):
        raise ValueError(f"Unexpected six-reaction certificate counts: {counts}")
    for name, stages in archive["counts"].items():
        total, restricted = (
            sum(stages[group]["certificates"][index] for group in ("at_least_two_cross", "zero_or_one_cross"))
            for index in (0, 1)
        )
        if counts[name, 42] != restricted or counts[name, 42] + counts[name, 49] != total:
            raise ValueError(f"Unexpected cohort counts for {name}")
    return rows


def save_csv(path, header, rows, check):
    buffer = StringIO(newline="")
    output = csv.writer(buffer, lineterminator="\n")
    output.writerow(header)
    output.writerows(rows)
    data = buffer.getvalue().encode("utf-8")
    if check:
        if path.read_bytes() != data:
            raise ValueError(f"{path.name} differs from the exact archive export")
    else:
        path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-root", type=Path, default=HERE.parents[1])
    parser.add_argument("--check", action="store_true", help="Verify existing tables byte for byte.")
    args = parser.parse_args()

    seven = seven_rows(load(args.archive_root / "search/algebraic/m7_s7_close46_certs.json"))
    six = six_rows(load(args.archive_root / "search/m7_u42_four/m6_s6_certs.json"))
    save_csv(HERE / "ESM_1.csv",
             ("orbit_key", "smallest_universe", "reactions_in_source_order", "certificate_type",
              "coefficient_guards", "tests_and_multipliers_or_box_data", "level", "shifts"),
             seven, args.check)
    save_csv(HERE / "ESM_2.csv",
             ("orbit_key", "omitted_source", "smallest_universe", "reactions_in_source_order",
              "certificate_type", "tests_and_multipliers"),
             six, args.check)
    print(f"Online Resource 1: {len(seven)} orbit rows (5 in U42).")
    print(f"Online Resource 2: {len(six)} orbit rows (43 in U42).")


if __name__ == "__main__":
    main()
