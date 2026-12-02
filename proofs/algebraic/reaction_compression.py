#!/usr/bin/env python3
"""Exact support minimization, independently for each reactant monomial."""
from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

import sympy as sp
import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest

PROJECT = Path(__file__).resolve().parents[2]
RUN_DIR = PROJECT / "experiments/runs/algebraic"
sys.path.insert(0, str(PROJECT / "search/inverse"))
from verify_witness import (
    COMPLEXES, MONOMIALS, SPECIES, SIGNED_MONOMIAL_INDICES, VARIABLES,
    coefficient_rows, coefficients_from_field, command_line,
    parameter_polynomials, reaction_polynomials, verify_parameters, verify_reactions, write_json,
)


def load_rows(path):
    data = json.loads(path.read_text())
    values = data.get("parameters21")
    if values is not None:
        return coefficient_rows(values, 7)
    values = [[data["params_21d"][f"{name}{i}"] for i in range(7)] for name in "abc"]
    normalized = coefficient_rows(values, 7)
    rows = coefficients_from_field(reaction_polynomials(data["reactions_49"]))
    coordinates = dict(zip(VARIABLES, map(sp.Rational, data["coordinate_scale"]), strict=True))
    scales = list(map(sp.Rational, data["row_scale"]))
    expected = tuple(tuple(value * scale / MONOMIALS[index].subs(coordinates)
                           for value, index in zip(row, indices, strict=True))
                     for row, indices, scale in zip(normalized, SIGNED_MONOMIAL_INDICES, scales, strict=True))
    if rows != expected:
        raise ArithmeticError("The saved reactions disagree with the restored physical vector field")
    return rows


def cone_slacks(rows):
    a, b, c = rows
    return b[6]+c[6]-a[3], a[6]+c[5]-b[3], a[5]+b[5]-c[3]


def reactant_columns(reactant_index, universe):
    reactant = set(COMPLEXES[reactant_index])
    products = [i for i in range(8 if universe == 49 else 7) if i != reactant_index]
    return {i: tuple(int(s in (reactant ^ set(COMPLEXES[i]))) for s in SPECIES) for i in products}


def minimum_group(reactant_index, target, universe):
    if not any(target):
        return [], 0
    target = sp.Matrix(target)
    columns = reactant_columns(reactant_index, universe)
    for support_size in (1, 2, 3):
        for support in combinations(columns, support_size):
            matrix = sp.Matrix.hstack(*(sp.Matrix(columns[i]) for i in support))
            augmented, pivots = matrix.row_join(target).rref()
            if pivots != tuple(range(support_size)):
                continue
            rates = augmented[:support_size, -1]
            if min(rates) > 0:
                return [{"reactant": list(COMPLEXES[reactant_index]), "product": list(COMPLEXES[i]),
                         "rate": str(rate)} for i, rate in zip(support, rates, strict=True)], support_size
    raise ValueError(f"No decomposition for {COMPLEXES[reactant_index]} in the {universe}-reaction universe")


def compress(rows, *, universe=49):
    """Minimize the number of reactions with precisely the supplied vector field.

    Columns for one reactant are its allowed unsigned net changes. A dependent
    support can be reduced by moving along a null vector until a rate vanishes.
    Thus a minimum has independent columns and at most three per reactant.
    The seven monomial blocks are independent and their minima add.
    """
    rows = coefficient_rows(rows, 7)
    if universe not in (42, 49) or min(value for row in rows for value in row) < 0:
        raise ValueError("Expected nonnegative coefficients and a 42- or 49-reaction universe")
    if universe == 42 and min(cone_slacks(rows)) < 0:
        raise ValueError("The vector field is outside the 42-reaction cone")
    by_monomial = [dict(zip(indices, row, strict=True)) for row, indices in
                   zip(rows, SIGNED_MONOMIAL_INDICES, strict=True)]
    reactions, minima = [], []
    for reactant in range(7):
        group, size = minimum_group(reactant, [row[reactant] for row in by_monomial], universe)
        reactions.extend(group)
        minima.append(size)
    if reaction_polynomials(reactions) != parameter_polynomials(rows):
        raise ArithmeticError("The minimum support does not reproduce the exact ODE")
    return reactions, minima


def block_projections(reactant, target, smaller_than):
    """Project exactly onto the possible lower-support spans in this block."""
    if smaller_than == 0:
        return
    yield (sp.S.Zero,)*3, 0
    columns = list(reactant_columns(reactant, 49).values())
    for size in range(1, smaller_than):
        for support in combinations(columns, size):
            matrix = sp.Matrix(support).T
            gram = matrix.T*matrix
            if gram.det() == 0:
                continue
            rates = gram.inv()*matrix.T*sp.Matrix(target)
            if min(rates) > 0:
                yield tuple(matrix*rates), size


def perturb_and_compress(original, max_relative):
    """Try small rational coefficient changes with exact root-count acceptance."""
    rows = [list(row) for row in original]
    entries = [dict((monomial, i) for i, monomial in enumerate(indices)) for indices in SIGNED_MONOMIAL_INDICES]
    original_norm_squared = sum(value**2 for row in original for value in row)
    tried = set()
    steps = []
    for _ in range(21):
        _, minima = compress(rows)
        variants = []
        for reactant, count in enumerate(minima):
            indices = [row[reactant] for row in entries]
            target = [row[i] for row, i in zip(rows, indices, strict=True)]
            for block, projected_count in block_projections(reactant, target, count):
                projected = [row.copy() for row in rows]
                for row, i, value in zip(projected, indices, block, strict=True):
                    row[i] = value
                relative_squared = sum((a-b)**2 for left, right in zip(projected, original)
                                       for a, b in zip(left, right))/original_norm_squared
                if relative_squared <= max_relative**2:
                    variants.append((projected_count-count, relative_squared, reactant, block, projected))
        for _, distance, reactant, block, projected in sorted(variants, key=lambda trial: trial[:4]):
            token = tuple(map(tuple, projected))
            if token in tried:
                continue
            tried.add(token)
            report = verify_parameters(projected)
            if (report["num_positive"], report["num_positive_nondegenerate"], report["num_stable"]) != (5, 5, 3):
                continue
            steps.append({"reactant": list(COMPLEXES[reactant]), "target": list(map(str, block)),
                          "relative_coefficient_error_squared": str(distance)})
            rows = projected
            break
        else:
            break
    reactions, minima = compress(rows)
    return {"variants_tried": len(tried), "steps": steps, "reaction_count": len(reactions),
            "minimum_support_by_reactant": minima, "reactions": reactions}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-relative-perturbation", type=sp.Rational, default=sp.S.Zero,
                        help="optional relative Euclidean coefficient change, e.g. 1/50")
    args = parser.parse_args()
    if not 0 <= args.max_relative_perturbation < 1:
        parser.error("The relative coefficient change must lie in [0, 1)")
    paths = [PROJECT / "search/inverse/candidates" / filename for filename in
             ("five_roots_integer_rates.json", "09b86612f0c69a98.json")]
    paths.append(PROJECT / "search/numerical/candidates/ac1e952cd1497377.json")
    run = RUN_DIR / "compression"
    results = {}
    for path in paths:
        rows = load_rows(path)
        reactions, minima = compress(rows)
        report = verify_reactions(reactions)
        assert report["num_positive_nondegenerate"] == 5 and report["num_stable"] == 3
        report.update({"source": str(path.relative_to(PROJECT)), "reaction_count": len(reactions),
                       "basis_count": sum(value != 0 for row in rows for value in row),
                       "minimum_support_by_reactant": dict(zip(("0", "A", "B", "C", "AB", "AC", "BC"), minima)),
                       "exact_minimal_for_original_vector_field": True})
        write_json(run / f"{path.stem}.json", report)
        results[path.stem] = {key: report[key] for key in
                              ("basis_count", "reaction_count", "num_positive_nondegenerate", "num_stable",
                               "minimum_support_by_reactant")}
        if args.max_relative_perturbation:
            perturbation = perturb_and_compress(rows, args.max_relative_perturbation)
            results[path.stem]["perturbation"] = {k: v for k, v in perturbation.items() if k != "reactions"}
            if perturbation["steps"]:
                perturbed = verify_reactions(perturbation["reactions"])
                assert (perturbed["num_positive"], perturbed["num_positive_nondegenerate"],
                        perturbed["num_stable"]) == (5, 5, 3)
                perturbed.update(perturbation, source=str(path.relative_to(PROJECT)))
                write_json(run / f"{path.stem}_perturbed.json", perturbed)
    write_json(run / "summary.json", results)
    write_manifest(run, project=PROJECT.name, track="exact reaction compression", command=command_line(),
                   seed=None, summary=results)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
