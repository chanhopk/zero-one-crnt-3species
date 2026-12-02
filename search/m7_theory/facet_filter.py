"""Exact mixed-volume and fixed-ratio Bernstein face filters for seven sources."""

from __future__ import annotations

from itertools import combinations, permutations
import json
import os
from pathlib import Path
import time

import numpy as np

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
LAB = PROJECT
RUN = Path(os.environ.get("M7_RUN_DIR", PROJECT / "experiments/runs")) / "m7_theory"
COMPLEXES = np.array([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
                      (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)], dtype=np.int8)
NAMES = ("0", "A", "B", "C", "AB", "AC", "BC", "ABC")
TRIANGLES = {"A=1": (1, 4, 5), "B=1": (2, 4, 6), "C=1": (3, 5, 6),
             "sum=2": (4, 5, 6)}
SQUARES = {"A=0": (0, 2, 3, 6), "B=0": (0, 1, 3, 5), "C=0": (0, 1, 2, 4)}
EDGES = (
    (0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4),
    (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6),
)
PRODUCTS = np.array([[p for p in range(8) if r != p] for r in range(7)], dtype=np.int8)
PERMS = tuple(permutations(range(3)))
COL_PERMS = np.array([
    [np.flatnonzero(np.all(COMPLEXES == v[list(p)], axis=1))[0] for v in COMPLEXES]
    for p in PERMS
])
TRIPLES = tuple(dict.fromkeys(
    list(TRIANGLES.values()) + [vertices[:i] + vertices[i+1:] for vertices in SQUARES.values() for i in range(4)]
))


def determinant(c):
    return np.sum(c[:, 0] * np.cross(c[:, 1], c[:, 2]), axis=1)


def generic_nonsingular(nonzero):
    return np.logical_or.reduce([np.all(nonzero[:, range(3), p], axis=1) for p in PERMS])


def canonical(products):
    """Choose the lexicographically first topology among its S3 relabelings."""
    weights = 8 ** np.arange(6, -1, -1)
    code = products @ weights
    return np.logical_and.reduce([
        code <= mapping[products[:, np.argsort(mapping[:7])]] @ weights
        for mapping in COL_PERMS
    ])


def screen(products):
    vectors = COMPLEXES[products] - COMPLEXES[:7]
    supports = vectors != 0
    zero_minors = {t: determinant(vectors[:, t, :]) == 0 for t in TRIPLES}
    structural_zeros = {t: ~generic_nonsingular(supports[:, t, :]) for t in TRIPLES}
    edge_fail = {
        edge: np.all(np.cross(vectors[:, edge[0]], vectors[:, edge[1]]) == 0, axis=1)
        for edge in EDGES
    }
    generic_edge_fail = np.logical_or.reduce([
        np.sum(supports[:, [i, j], :].any(axis=1), axis=1) == 1 for i, j in EDGES
    ])
    generic_facet_fail = []
    actual_facet_fail = {}
    possible_square = {}
    for name, triangle in TRIANGLES.items():
        actual_facet_fail[name] = zero_minors[triangle]
        generic_facet_fail.append(structural_zeros[triangle])
    for name, square in SQUARES.items():
        triples = [square[:i] + square[i+1:] for i in range(4)]
        actual_facet_fail[name] = np.logical_and.reduce([zero_minors[t] for t in triples])
        generic_facet_fail.append(np.logical_and.reduce([structural_zeros[t] for t in triples]))
        circuit = [(-1)**i * determinant(vectors[:, t, :]) for i, t in enumerate(triples)]
        possible_square[name] = np.prod(circuit, axis=0) > 0
    edge_free = ~np.logical_or.reduce(list(edge_fail.values()))
    mv5 = ~(generic_edge_fail | np.logical_or.reduce(generic_facet_fail))
    universal = ~edge_free | np.logical_or.reduce(list(actual_facet_fail.values()))
    survivor = mv5 & ~universal
    active_mixed = np.sum(vectors[:, (6, 5, 4), (0, 1, 2)] > 0, axis=1)
    bdet = determinant(vectors[:, (6, 5, 4), :])
    return {
        "all": np.ones(len(products), dtype=bool),
        "supports_mv5": mv5,
        "mv5_edge_obstruction": mv5 & ~edge_free,
        "mv5_edge_free_facet_obstruction": mv5 & edge_free & universal,
        "mv5_fixed_ratio_generic_degree5": survivor,
        "mv5_survivor_two_or_three_mixed": survivor & (active_mixed >= 2),
        "two_or_three_mixed_survivor_negative_B": survivor & (active_mixed >= 2) & (bdet < 0),
        "two_or_three_mixed_survivor_positive_B": survivor & (active_mixed >= 2) & (bdet > 0),
        **{f"mv5_edge_{NAMES[i]}_{NAMES[j]}": mv5 & edge_fail[i, j] for i, j in EDGES},
        **{f"mv5_edge_free_facet_{name}": mv5 & edge_free & bad
           for name, bad in actual_facet_fail.items()},
        **{f"survivor_positive_rate_exception_{name}": survivor & possible
           for name, possible in possible_square.items()},
    }


def positive_flux_feasible(products):
    """A strictly positive null vector exists iff positive circuits cover every column."""
    vectors = COMPLEXES[products] - COMPLEXES[:7]
    coverage = np.zeros(vectors.shape[:2], dtype=bool)
    for pair in combinations(range(7), 2):
        i, j = pair
        covers = np.all(vectors[:, i] + vectors[:, j] == 0, axis=1)
        coverage[:, pair] |= covers[:, None]
    for triple in combinations(range(7), 3):
        v = vectors[:, triple, :]
        covers = np.zeros(len(v), dtype=bool)
        for a, b in combinations(range(3), 2):
            cof = v[:, [1, 2, 0], a] * v[:, [2, 0, 1], b] - v[:, [1, 2, 0], b] * v[:, [2, 0, 1], a]
            same_sign = np.all(cof > 0, axis=1) | np.all(cof < 0, axis=1)
            covers |= same_sign & np.all(np.einsum("ni,nij->nj", cof, v) == 0, axis=1)
        coverage[:, triple] |= covers[:, None]
    for quad in combinations(range(7), 4):
        minors = np.column_stack([
            (-1)**i * determinant(vectors[:, quad[:i] + quad[i+1:], :]) for i in range(4)
        ])
        covers = np.all(minors > 0, axis=1) | np.all(minors < 0, axis=1)
        coverage[:, quad] |= covers[:, None]
    return np.all(coverage, axis=1)


def main():
    started = time.perf_counter()
    counters = {k: {} for k in ("49", "42", "49_mod_s3", "42_mod_s3")}
    candidates = []
    for start in range(0, 7**7, 16384):
        index = np.arange(start, min(start + 16384, 7**7))
        choices = (index[:, None] // (7 ** np.arange(6, -1, -1))) % 7
        products = PRODUCTS[np.arange(7), choices]
        cases = screen(products)
        in42 = np.all(products < 7, axis=1)
        representative = canonical(products)
        for group, keep in (
            ("49", cases["all"]), ("42", in42),
            ("49_mod_s3", representative), ("42_mod_s3", in42 & representative),
        ):
            for label, mask in cases.items():
                counters[group][label] = counters[group].get(label, 0) + int(np.sum(keep & mask))
        candidates.append(products[representative & cases["mv5_survivor_two_or_three_mixed"]])
    assert counters["49"]["all"] == 7**7
    assert counters["42"]["all"] == 6**7
    for c in counters.values():
        assert c["supports_mv5"] == (
            c["mv5_edge_obstruction"] + c["mv5_edge_free_facet_obstruction"]
            + c["mv5_fixed_ratio_generic_degree5"]
        )
    RUN.mkdir(parents=True, exist_ok=True)
    candidates = np.concatenate(candidates)
    np.save(RUN / "facet_survivors_mod_s3.npy", candidates)
    vectors = COMPLEXES[candidates] - COMPLEXES[:7]
    negative = determinant(vectors[:, (6, 5, 4), :]) < 0
    positive_flux = positive_flux_feasible(candidates)
    kept = candidates[negative & positive_flux]
    np.save(RUN / "facet_flux_survivors_mod_s3.npy", kept)
    data = {
        "tier": "T2", "counts": counters, "elapsed_seconds": time.perf_counter()-started,
        "negative_determinant_positive_flux_mod_s3": {
            "49": len(kept), "42": int(np.sum(np.all(kept < 7, axis=1))),
        },
        "survivors_schema": "Seven product indices in source order 0,A,B,C,AB,AC,BC.",
        "facet_counts_scope": "Rank obstructions counted only after the edge filter.",
        "exceptions_scope": "Positive-rate binomial exceptional hypersurfaces on generic degree-five survivors.",
    }
    (RUN / "facets.json").write_text(json.dumps(data, indent=2) + "\n")
    write_manifest(RUN / "facet-filter", project=PROJECT.name, track="m7 theory",
                   command=f"python3 -B {__file__}", seed=None,
                   summary=data, repo_root=LAB)
    print(json.dumps({g: {k:v for k,v in d.items() if not k.startswith(
        ("mv5_edge_", "survivor_positive_rate_exception_")) or k.endswith("obstruction")}
        for g,d in counters.items()}, indent=2), flush=True)


if __name__ == "__main__":
    main()
