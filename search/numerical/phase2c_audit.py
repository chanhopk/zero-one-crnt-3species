"""Exact five-source BKK and reaction-list audit for exactC."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


NUMERICAL = Path(__file__).resolve().parent
PROJECT = NUMERICAL.parents[1]
OUTPUT = PROJECT / "experiments/runs/five-source"
DATASET = PROJECT / "literature/data/375_multistable_networks.json"
NAMES = ("0", "A", "B", "C", "A+B", "A+C", "B+C", "A+B+C")
COMPLEXES = tuple(tuple(int(s in c) for s in "ABC") for c in NAMES)


def signed_cofactors(sources):
    points = [COMPLEXES[s] for s in sources]
    return [
        (-1)**i * int(sp.Matrix([[1, *p] for j, p in enumerate(points) if j != i]).det())
        for i in range(len(points))
    ]


def five_sources():
    table = []
    for support in combinations(range(7), 5):
        cofactors = signed_cofactors(support)
        assert sum(cofactors) == 0
        assert all(sum(c * COMPLEXES[s][i] for c, s in zip(cofactors, support)) == 0
                   for i in range(3))
        # The two triangulations are given by the two signs of the affine
        # circuit, with any zero-coefficient vertices included as a join.
        volume = sum(c for c in cofactors if c > 0)
        assert volume == -sum(c for c in cofactors if c < 0)
        table.append({
            "sources": support, "source_labels": [NAMES[i] for i in support],
            "omitted": sorted(set(range(7)) - set(support)),
            "signed_cofactors": cofactors, "normalized_volume": volume,
            "bkk_bound": volume,
        })
    assert len(table) == 21
    return {
        "tier": "T2",
        "generic_common_support_bkk_histogram": dict(Counter(row["bkk_bound"] for row in table)),
        "max_bkk": max(row["bkk_bound"] for row in table),
        "supports_requiring_four_root_search": sum(row["bkk_bound"] >= 4 for row in table),
        "supports": table,
    }


def decode(entry):
    ys, ns = entry["Y"], entry["N"]
    assert len(ys) == len(ns) == 3 and all(len(row) == 6 for row in ys + ns)
    assert sp.Matrix(ns).rank() == 3
    reactions = []
    for j in range(6):
        source = tuple(ys[i][j] for i in range(3))
        product = tuple(ys[i][j] + ns[i][j] for i in range(3))
        r, p = COMPLEXES.index(source), COMPLEXES.index(product)
        assert r < 7 and r != p
        reactions.append((r, p))
    assert len(set(reactions)) == 6
    return reactions


def ode_cone(reactions):
    # For a bimolecular source with missing species i, production of i is
    # feasible in the 42-cone iff its rate is covered by the combined losses
    # of the two present species. Other ABC products split at the same rates.
    bimolecular_additions = [r for r, p in reactions if r >= 4 and p == 7]
    if not bimolecular_additions:
        return "all_positive_rates"
    for r in bimolecular_additions:
        if not any(s == r and any(a > b for a, b in zip(COMPLEXES[r], COMPLEXES[p]))
                   for s, p in reactions):
            return "no_positive_rates"
    return "some_positive_rates"


def audit_dataset():
    raw = DATASET.read_bytes()
    source = json.loads(raw)["networks"]
    records = []
    keys = set()
    for entry in source:
        pairs = decode(entry)
        candidate_index = entry["candidate_index"]
        keys.add(candidate_index)
        abc = sum(p == 7 for _, p in pairs)
        sources = sorted({r for r, _ in pairs})
        missing = sorted(set(range(7)) - set(sources))
        records.append({
            "candidate_index": candidate_index, "reaction_pairs": pairs,
            "distinct_sources": len(sources), "missing_sources": missing,
            "literal_42": abc == 0, "abc_products": abc,
            "ode_realizability_in_42": ode_cone(pairs),
            "maple_data_present": entry["maple_verification"] is not None,
        })
    assert len(records) == 375 and len(keys) == 375
    assert len({tuple(sorted(map(tuple, r["reaction_pairs"]))) for r in records}) == 375
    return {
        "tier": "T2", "dataset": str(DATASET), "sha256": sha256(raw).hexdigest(),
        "networks": len(records),
        "literal_42": sum(r["literal_42"] for r in records),
        "with_abc_product": sum(not r["literal_42"] for r in records),
        "total_abc_product_reactions": sum(r["abc_products"] for r in records),
        "by_ode_realizability_in_42": dict(Counter(r["ode_realizability_in_42"] for r in records)),
        "by_distinct_source_count": dict(Counter(r["distinct_sources"] for r in records)),
        "maple_data_present": sum(r["maple_data_present"] for r in records),
        "records": records,
    }


def main():
    OUTPUT.mkdir(parents=True, exist_ok=True)
    for name, data in (("five_source_bkk", five_sources()), ("dataset_audit", audit_dataset())):
        (OUTPUT / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")
        details = {k: v for k, v in data.items() if k not in ("supports", "records")}
        print(name, json.dumps(details), flush=True)


if __name__ == "__main__":
    main()
