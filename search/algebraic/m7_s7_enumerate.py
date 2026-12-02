#!/usr/bin/env python3
"""Exact seven-source funnel and positive-kernel screening for three species."""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
import json
import os
from math import comb, gcd
from pathlib import Path
import shlex
import sys

import numpy as np

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
LAB = PROJECT
RUN = Path(os.environ.get("M7_RUN_DIR", PROJECT / "experiments/runs")) / "m7_s7"
CATALOG = Path(os.environ.get("M7_CATALOG_PATH", HERE / "m7_s7_survivors.json"))

# Product codes are binary masks with A=1, B=2, C=4. Source order is numeric.
SOURCES = tuple(range(7))
NAMES = ("0", "A", "B", "AB", "C", "AC", "BC", "ABC")
CUBE = tuple(tuple((mask >> i) & 1 for i in range(3)) for mask in range(8))
EXPONENTS = CUBE[:7]
PRODUCTS = tuple(tuple(p for p in range(8) if s != p) for s in SOURCES)
CROSS_TERMS = ((6, 1), (5, 2), (3, 4))


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])


def add(a, b):
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2])


def mask_of(indices):
    return sum(1 << i for i in indices)


def primitive(vector):
    divisor = gcd(*vector)
    return tuple(v // divisor for v in vector)


def normals(directions):
    return {primitive(n) for a in directions for b in directions if any(n := cross(a, b))}


DIRECTIONS = tuple(v for v in product((-1, 0, 1), repeat=3) if any(v))
DIRECTION_BITS = {v: 1 << i for i, v in enumerate(DIRECTIONS)}
COLUMN = tuple({p: sub(CUBE[p], CUBE[s]) for p in PRODUCTS[s]} for s in SOURCES)
NEGATIVE_MASKS = tuple(sorted({
    mask_of(i for i, v in enumerate(DIRECTIONS) if dot(n, v) < 0)
    for n in normals(DIRECTIONS)
}))
PLANES = {
    (a, b): mask_of(i for i, v in enumerate(DIRECTIONS) if dot(cross(a, b), v) != 0)
    for a in DIRECTIONS for b in DIRECTIONS
}
SHARED_NORMALS = tuple(sorted(normals({sub(a, b) for a in EXPONENTS for b in EXPONENTS})))


def direction_rank(columns):
    if not columns:
        return 0
    bits = 0
    for col in columns:
        bits |= DIRECTION_BITS[col]
    first = columns[0]
    for second in columns[1:]:
        outside = PLANES[first, second]
        if outside:
            return 3 if outside & bits else 2
    return 1


@cache
def has_positive_kernel(bits):
    """For full rank, check every possible extreme ray of the dual cone."""
    return all(bits & negative for negative in NEGATIVE_MASKS)


def relabelings():
    for permutation in permutations(range(3)):
        mapping = tuple(sum(CUBE[mask][i] << permutation[i] for i in range(3)) for mask in range(8))
        inverse = tuple(mapping.index(s) for s in SOURCES)
        yield mapping, inverse


def labeled_orbits():
    actions = tuple(relabelings())[1:]
    for network in product(*PRODUCTS):
        images = {network}
        for mapping, inverse in actions:
            image = tuple(mapping[network[i]] for i in inverse)
            if image < network:
                break
            images.add(image)
        else:
            yield network, len(images)


def burnside():
    fixed = []
    for mapping, _ in relabelings():
        visited = set()
        count = 1
        for source in SOURCES:
            if source in visited:
                continue
            orbit = [source]
            while mapping[orbit[-1]] != source:
                orbit.append(mapping[orbit[-1]])
            visited.update(orbit)
            count *= sum(
                p != source
                for p in range(8)
                if iterate_mapping(mapping, p, len(orbit)) == p
            )
        fixed.append(count)
    return sum(fixed) // 6, fixed


def iterate_mapping(mapping, point, count):
    for _ in range(count):
        point = mapping[point]
    return point


@cache
def support_face(mask, normal):
    points = [p for i, p in enumerate(EXPONENTS) if (mask >> i) & 1]
    height = max(dot(normal, p) for p in points)
    return tuple(p for p in points if dot(normal, p) == height)


def face_hull(points, normal):
    drop = max(range(3), key=lambda i: abs(normal[i]))
    a, b = (i for i in range(3) if i != drop)
    ordered = sorted(points, key=lambda p: (p[a], p[b]))

    def chain(sequence):
        hull = []
        for p in sequence:
            while len(hull) >= 2:
                u, v = hull[-2:]
                if (v[a]-u[a])*(p[b]-u[b]) > (v[b]-u[b])*(p[a]-u[a]):
                    break
                hull.pop()
            hull.append(p)
        return hull

    return chain(ordered)[:-1] + chain(reversed(ordered))[:-1]


@cache
def six_volume(masks):
    """Integer six-times Euclidean volume of a Minkowski sum."""
    if not all(masks):
        return 0
    total = 0
    for normal in SHARED_NORMALS:
        faces = [support_face(mask, normal) for mask in masks]
        face = {(0, 0, 0)}
        for points in faces:
            face = {add(p, q) for p in face for q in points}
        if len(face) < 3:
            continue
        hull = face_hull(face, normal)
        p = hull[0]
        for q, r in zip(hull[1:-1], hull[2:]):
            oriented = dot(normal, cross(sub(q, p), sub(r, p)))
            total += dot(p, cross(q, r)) * (1 if oriented > 0 else -1)
    return total


@cache
def mixed_volume(masks):
    if not all(masks):
        return 0
    value = sum(
        (-1)**(3-size) * sum(six_volume(subset) for subset in combinations(masks, size))
        for size in (1, 2, 3)
    )
    assert value >= 0 and value % 6 == 0, (masks, value)
    return value // 6


def check_volumes():
    zero_mixed = tuple(127 ^ (1 << s) for s, _ in CROSS_TERMS)
    cases = {
        "full seven-source": ((127,)*3, 5),
        "zero-mixed": (tuple(sorted(zero_mixed)), 5),
        "six-source omit zero": ((126,)*3, 4),
        "five-source volume three": ((mask_of((0, 1, 3, 5, 6)),)*3, 3),
        "four-source tetrahedron": ((mask_of((0, 3, 5, 6)),)*3, 2),
        "coincident segments": ((3,)*3, 0),
        "coordinate segments": ((3, 5, 17), 1),
    }
    for name, (masks, expected) in cases.items():
        actual = mixed_volume(masks)
        assert actual == expected, (name, actual, expected)
    return {name: expected for name, (_, expected) in cases.items()}


def partitions(indices):
    """Unordered set partitions, with blocks ordered by first member."""
    if not indices:
        yield ()
        return
    head, *tail = indices
    for partition in partitions(tail):
        yield ((head,), *partition)
        for i, block in enumerate(partition):
            yield partition[:i] + ((head, *block),) + partition[i+1:]


def weight_cells(heights):
    """Enumerate exact isolated intersections with the ordered weight strata."""
    for partition in partitions(SOURCES):
        if len(partition) != 4:
            continue
        edges = [(block[0], j) for block in partition for j in block[1:]]
        rows = [sub(EXPONENTS[j], EXPONENTS[i]) for i, j in edges]
        a, b, c = rows
        cofactors = cross(b, c), cross(c, a), cross(a, b)
        determinant = dot(a, cofactors[0])
        if determinant == 0:
            continue
        vector = tuple(
            sum((heights[i]-heights[j])*u[k] for (i, j), u in zip(edges, cofactors))
            for k in range(3)
        )
        if determinant < 0:
            vector = tuple(-entry for entry in vector)
        multiplicity = abs(determinant)
        weights = [h*multiplicity + dot(exponent, vector) for h, exponent in zip(heights, EXPONENTS)]
        blocks = tuple(sorted(partition, key=lambda block: weights[block[0]]))
        assert all(len({weights[j] for j in block}) == 1 for block in blocks)
        assert len({weights[block[0]] for block in blocks}) == 4
        yield blocks, multiplicity


HEIGHTS = tuple(64**j for j in SOURCES)
WEIGHT_CELLS = tuple(weight_cells(HEIGHTS))
MIRROR_CELLS = tuple(weight_cells(HEIGHTS[::-1]))


@cache
def degree_from_matroid(bases, reverse=False):
    """Count generic torus solutions by exact initial systems."""
    @cache
    def rank(mask):
        return max((mask & basis).bit_count() for basis in bases)

    degree = 0
    for blocks, multiplicity in (MIRROR_CELLS if reverse else WEIGHT_CELLS):
        prefix = 0
        for block in blocks:
            new = prefix | mask_of(block)
            new_rank = rank(new)
            if new_rank - rank(prefix) != len(block) - 1:
                break
            if any(rank(new ^ (1 << j)) != new_rank for j in block):
                break
            prefix = new
        else:
            degree += multiplicity
    return degree


TRIPLES = tuple(combinations(SOURCES, 3))


def generic_degree(columns):
    bases = tuple(
        mask_of((i, j, k)) for i, j, k in TRIPLES
        if PLANES[columns[i], columns[j]] & DIRECTION_BITS[columns[k]]
    )
    degree = degree_from_matroid(bases)
    assert degree == degree_from_matroid(bases, reverse=True), columns
    return degree


def audit_positive_kernels(columns, expected):
    """Replay the dual test using primal positive circuits on every rank-three orbit."""
    field = np.asarray(columns, dtype=np.int8)
    covered = np.zeros(len(columns), dtype=np.int8)
    determinants = {ijk: (field[:, ijk[0]] * np.cross(field[:, ijk[1]], field[:, ijk[2]])).sum(axis=1)
                    for ijk in TRIPLES}
    for i, j in combinations(SOURCES, 2):
        positive = (field[:, i] + field[:, j] == 0).all(axis=1)
        covered[positive] |= mask_of((i, j))
    for i, j, k in TRIPLES:
        a, b, c = field[:, i], field[:, j], field[:, k]
        normal = np.cross(a, b)
        pivot = abs(normal).argmax(axis=1)[:, None]
        cofactors = np.column_stack([np.take_along_axis(v, pivot, axis=1)
                                    for v in (np.cross(b, c), np.cross(c, a), normal)])
        positive = (determinants[i, j, k] == 0) & (
            (cofactors > 0).all(axis=1) | (cofactors < 0).all(axis=1)
        )
        covered[positive] |= mask_of((i, j, k))
    for indices in combinations(SOURCES, 4):
        triples = reversed(tuple(combinations(indices, 3)))
        cofactors = np.column_stack([(-1)**i * determinants[triple] for i, triple in enumerate(triples)])
        positive = (cofactors > 0).all(axis=1) | (cofactors < 0).all(axis=1)
        covered[positive] |= mask_of(indices)
    assert np.array_equal(covered == 127, expected)
    return len(columns)


def enumerate_funnel():
    stages = ("all", "rank_3", "positive_kernel", "cross_at_least_2", "mixed_volume_5", "generic_degree_5")
    counts = {stage: [0, 0, 0, 0] for stage in stages}
    mixed_hist, degree_hist = Counter(), Counter()
    survivors = []
    full_rank, feasible = [], []

    def record(stage, orbit_size, u42):
        tallies = counts[stage]
        tallies[0] += 1
        tallies[1] += orbit_size
        tallies[2] += u42
        tallies[3] += u42 * orbit_size

    for network, orbit_size in labeled_orbits():
        u42 = 7 not in network
        record("all", orbit_size, u42)
        columns = tuple(COLUMN[s][p] for s, p in enumerate(network))
        if direction_rank(columns) != 3:
            continue
        record("rank_3", orbit_size, u42)
        bits = 0
        for column in columns:
            bits |= DIRECTION_BITS[column]
        full_rank.append(columns)
        feasible.append(has_positive_kernel(bits))
        if not feasible[-1]:
            continue
        record("positive_kernel", orbit_size, u42)
        active_cross = sum(bool(network[s] & bit) for s, bit in CROSS_TERMS)
        if active_cross < 2:
            continue
        record("cross_at_least_2", orbit_size, u42)
        masks = tuple(mask_of(j for j, column in enumerate(columns) if column[i]) for i in range(3))
        volume = mixed_volume(tuple(sorted(masks)))
        mixed_hist[volume] += 1
        if volume != 5:
            continue
        record("mixed_volume_5", orbit_size, u42)
        degree = generic_degree(columns)
        assert 0 <= degree <= 5
        degree_hist[degree] += 1
        if degree == 5:
            record("generic_degree_5", orbit_size, u42)
        survivors.append({
            "p": network, "orbit": orbit_size, "u": 42 if u42 else 49, "cross": active_cross,
            "masks": masks, "degree": degree,
        })

    orbit_count, fixed = burnside()
    assert counts["all"] == [orbit_count, 7**7, 46800, 6**7], counts["all"]
    return {
        "order": NAMES, "sources": SOURCES, "columns": ["p", "orbit", "u", "cross", "masks", "degree"],
        "count_columns": ["orbits", "labeled", "U42_orbits", "U42_labeled"],
        "counts": counts, "burnside_fixed_counts": fixed, "mixed_volume_checks": check_volumes(),
        "positive_kernel_primal_audit_orbits": audit_positive_kernels(full_rank, feasible),
        "mixed_volume_orbits": dict(sorted(mixed_hist.items())),
        "generic_degree_orbits_among_mv5": dict(sorted(degree_hist.items())),
        "tropical_weight_cells": [len(WEIGHT_CELLS), len(MIRROR_CELLS)],
        "survivors": [list(entry.values()) for entry in survivors],
    }


PROJECTIONS = tuple(
    next(tuple(mapping.index(s) for s in SOURCES) for mapping, _ in relabelings()
         if mapping[1 << axis] == 4)
    for axis in range(3)
)
PAIRS = ((0, 4), (1, 5), (2, 6), (3,))


def eliminant(columns, indices):
    """Integer coefficients of the rate-monomial expansion of the Segre condition."""
    minors = []
    for omitted in range(4):
        terms = []
        for choice in product(*(pair for i, pair in enumerate(PAIRS) if i != omitted)):
            i, j, k = (indices[s] for s in choice)
            det = dot(columns[i], cross(columns[j], columns[k]))
            if det:
                terms.append((sum(s >> 2 for s in choice), (i, j, k), (-1)**omitted * det))
        minors.append(terms)
    coefficients = [Counter() for _ in range(6)]
    for i, j, sign in ((0, 3, 1), (1, 2, -1)):
        for d1, mono1, v1 in minors[i]:
            for d2, mono2, v2 in minors[j]:
                monomial = tuple(sorted(mono1 + mono2))
                coefficients[d1+d2][monomial] += sign*v1*v2
    return tuple({m: v for m, v in coeff.items() if v} for coeff in coefficients)


def permits_alternation(coefficients):
    return any(
        all(any(value*sign*(-1)**degree > 0 for value in terms.values())
            for degree, terms in enumerate(coefficients))
        for sign in (1, -1)
    )


def oriented_coefficients(projections):
    """Necessary strict inequalities when the quintic's leading sign is fixed."""
    inequalities = []
    for axis, (_, coeff) in enumerate(projections):
        signs = {1 if value > 0 else -1 for value in coeff[-1].values()}
        if len(signs) != 1:
            continue
        lead_sign = signs.pop()
        for degree, terms in enumerate(coeff[:-1]):
            sign = lead_sign * (-1)**(5-degree)
            oriented = {tuple(m.count(j) for j in SOURCES): sign*v for m, v in terms.items()}
            if any(v < 0 for v in oriented.values()):
                inequalities.append(((axis, degree), oriented))
    return inequalities


def incompatible_coefficients(projections):
    """Check whether two forced-positive polys have a nonpositive monomial sum."""
    for ((lhs_key, lhs), (rhs_key, rhs)) in combinations(oriented_coefficients(projections), 2):
        pos = {m: v for m, v in lhs.items() if v > 0}
        neg = {m: v for m, v in rhs.items() if v < 0}
        rhs_pos = {m: v for m, v in rhs.items() if v > 0}
        if len(pos) > len(neg) or len(rhs_pos) > len(lhs)-len(pos):
            continue
        target = next(iter(pos))
        for start in neg:
            shift = tuple(a-b for a, b in zip(target, start))
            matches = [neg.get(tuple(a-b for a, b in zip(m, shift)), 0) for m in pos]
            if not all(matches):
                continue
            shifted = {tuple(a+b for a, b in zip(m, shift)): v for m, v in rhs.items()}
            bound = [lhs.get(m, 0) for m, value in shifted.items() if value > 0]
            if any(v >= 0 for v in bound):
                continue
            multiplier = max(Fraction(v, -n) for v, n in zip(pos.values(), matches))
            assert multiplier > 0
            if all(lhs.get(m, 0) + multiplier*shifted.get(m, 0) <= 0 for m in lhs.keys() | shifted.keys()):
                return [lhs_key, rhs_key, shift, str(multiplier)]
    return None


def kernel_quartic_excluded(projections, rays):
    """Expand the deflated quartic exactly on nonnegative circuit coordinates."""
    forms = tuple(tuple((i, ray[j]) for i, ray in enumerate(rays) if ray[j]) for j in SOURCES)

    @cache
    def expand(monomial):
        if not monomial:
            return {(): 1}
        expanded = Counter()
        for r, a in forms[monomial[0]]:
            for term, b in expand(monomial[1:]).items():
                expanded[tuple(sorted((r, *term)))] += a*b
        return expanded

    for axis, (_, coeff) in enumerate(projections):
        signs = {1 if v > 0 else -1 for v in coeff[-1].values()}
        if len(signs) != 1:
            continue
        sign = signs.pop()
        # Accumulate first in k, and only then substitute to limit cancellations.
        partial = Counter()
        for degree in range(5, 0, -1):
            partial.update(coeff[degree])
            terms = {m: v for m, v in partial.items() if v}
            if not terms:
                return [axis, degree-1]
            common = Counter(next(iter(terms)))
            for m in terms:
                common &= Counter(m)
            oriented = Counter()
            for m, value in terms.items():
                reduced = tuple(sorted((Counter(m)-common).elements()))
                for term, coefficient in expand(reduced).items():
                    oriented[term] += coefficient*value*sign*(-1)**(5-degree)
            if max(oriented.values(), default=0) <= 0:
                return [axis, degree-1]
    return None


def coefficient_inequalities(projections):
    """Build coefficient and Newton inequalities with k0=kA=kB=kC=1."""
    def shifted_product(lhs, rhs, scale):
        terms = Counter()
        for m, a in lhs.items():
            for n, b in rhs.items():
                terms[add(m, n)] += scale*a*b
        return terms

    def trim(terms):
        terms = {m: v for m, v in terms.items() if v}
        if not any(v < 0 for v in terms.values()):
            return None
        minimum = tuple(map(min, zip(*terms)))
        return {sub(m, minimum): v for m, v in terms.items()}

    for axis, (_, coefficients) in enumerate(projections):
        lead_signs = {1 if v > 0 else -1 for v in coefficients[5].values()}
        if len(lead_signs) != 1:
            continue
        sign = lead_signs.pop()
        oriented = []
        for degree, terms in enumerate(coefficients):
            poly = Counter()
            for m, v in terms.items():
                poly[tuple(m.count(j) for j in (3, 5, 6))] += sign*(-1)**(5-degree)*v
            oriented.append(poly)
            if degree < 5 and (primitive_poly := trim(poly)) is not None:
                yield (axis, "coefficient", degree), primitive_poly
        for i in range(1, 5):
            poly = shifted_product(oriented[i], oriented[i], comb(5, i-1)*comb(5, i+1))
            poly.update(shifted_product(oriented[i-1], oriented[i+1], -comb(5, i)**2))
            if (primitive_poly := trim(poly)) is not None:
                yield (axis, "Newton", i), primitive_poly


def check_monomial_certificate(inequalities, certificate):
    """Verify a proposed nonnegative combination over QQ, with a strict summand."""
    combined = Counter()
    strict_weight = 0
    for key, shift, multiplier in certificate:
        weight = Fraction(multiplier)
        assert weight > 0 and min(shift) >= 0
        if key[1] == "coefficient":
            strict_weight += weight
        for m, value in inequalities[tuple(key)].items():
            combined[add(m, shift)] += weight*value
    return strict_weight > 0 and max(combined.values(), default=0) <= 0


def monomial_certificate(projections):
    """Propose small sparse certificates with LP and accept only rational replays."""
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    inequalities = dict(coefficient_inequalities(projections))
    for degree in range(4):
        matrix_rows = {}
        constraints = []
        ri, ci, weights = [], [], []
        for key, terms in inequalities.items():
            for shift in product(range(degree+1), repeat=3):
                if sum(shift) > degree:
                    continue
                j = len(constraints)
                constraints.append((key, shift))
                for m, value in terms.items():
                    ri.append(matrix_rows.setdefault(add(m, shift), len(matrix_rows)))
                    ci.append(j)
                    weights.append(value)
        if not constraints:
            continue
        matrix = csc_matrix((np.asarray(weights, dtype=float), (ri, ci)),
                            shape=(len(matrix_rows), len(constraints)))
        strict = np.array([[key[1] == "coefficient" for key, _ in constraints]], dtype=float)
        proposal = linprog(np.zeros(len(constraints)), A_ub=matrix, b_ub=np.zeros(len(matrix_rows)),
                           A_eq=strict, b_eq=[1], method="highs")
        if not proposal.success:
            continue
        certificate = []
        for (key, shift), value in zip(constraints, proposal.x):
            weight = Fraction(float(value)).limit_denominator(10**6)
            if weight > 0:
                certificate.append([key, shift, str(weight)])
        if check_monomial_certificate(inequalities, certificate):
            return certificate
    return None


def kernel_rays(columns):
    """Vertices of N k = 0, sum k = 1, k >= 0, via all positive circuits."""
    vertices = []
    for size in (2, 3, 4):
        for support in combinations(SOURCES, size):
            v = tuple(columns[i] for i in support)
            if size == 2:
                if v[0] != tuple(-entry for entry in v[1]):
                    continue
                weights = (1, 1)
            elif size == 3:
                normal = cross(v[0], v[1])
                if not any(normal) or dot(normal, v[2]):
                    continue
                pivot = next(i for i, entry in enumerate(normal) if entry)
                weights = (
                    cross(v[1], v[2])[pivot], cross(v[2], v[0])[pivot], normal[pivot],
                )
            else:
                complements = reversed(tuple(combinations(v, 3)))
                weights = tuple((-1)**i * dot(a, cross(b, c))
                                for i, (a, b, c) in enumerate(complements))
            if not (min(weights) > 0 or max(weights) < 0):
                continue
            ray = [0]*7
            for i, weight in zip(support, weights):
                ray[i] = abs(weight)
            assert all(sum(rate * c[k] for rate, c in zip(ray, columns)) == 0 for k in range(3))
            vertices.append(ray)
    assert all(any(ray[i] for ray in vertices) for i in SOURCES)
    return vertices


def sample_rates(vertices, samples, rng):
    scales = np.resize([0.25, 2.0, 4.0, 7.0, 10.0], samples)
    uniform = rng.random((samples, len(vertices)))
    weight = np.exp(scales[:, None] * np.log(10.0) * (uniform - uniform.max(axis=1, keepdims=True)))
    weight[0] = 1
    return (weight @ vertices) / weight.sum(axis=1, keepdims=True)


def evaluate_eliminant(coefficients, rates):
    dtype = np.longdouble
    rates = rates.astype(dtype)
    values = np.zeros((len(rates), 6), dtype=dtype)
    for degree, terms in enumerate(coefficients):
        if terms:
            powers = np.array(list(terms), dtype=np.intp)
            values[:, degree] = np.prod(rates[:, powers], axis=2) @ np.array(list(terms.values()))
    return values


def positive_projection_roots(polynomials):
    """Companion eigensolves after extracting the prescribed root at one."""
    low = -np.cumsum(polynomials[:, :-1], axis=1)
    high = np.cumsum(polynomials[:, :0:-1], axis=1)[:, ::-1]
    low_error = np.cumsum(abs(polynomials[:, :-1]), axis=1)
    high_error = np.cumsum(abs(polynomials[:, :0:-1]), axis=1)[:, ::-1]
    quotient = np.where(low_error <= high_error, low, high).astype(float)
    degree = np.max(np.where(quotient != 0., np.arange(5), -1), axis=1)
    pairs = [(i, 1.0) for i in range(len(polynomials))]
    for power in range(1, 5):
        rows = np.flatnonzero(degree == power)
        if not len(rows):
            continue
        companion = np.zeros((len(rows), power, power))
        companion[:, np.arange(1, power), np.arange(power-1)] = 1
        companion[:, :, -1] = -quotient[rows, :power] / quotient[rows, power, None]
        roots = np.linalg.eigvals(companion)
        valid = (roots.real > 0.) & (abs(roots.imag) <= 1e-8 * roots.real)
        for i, j in zip(*np.nonzero(valid)):
            root = float(roots[i, j].real)
            pairs.append((int(rows[i]), root))
    return pairs


def reconstruct(columns, indices, rates, polynomials):
    """Recover positive x,y at each projected root using the own-species sign."""
    full = (rates[:, :, None] * np.asarray(columns)[None, :, :])[:, indices, :]
    pairs = np.asarray(positive_projection_roots(polynomials))
    rows, z = pairs[:, 0].astype(int), pairs[:, 1]
    # Arrange equation rows according to the selected species permutation.
    a, b, c = (indices[s].bit_length()-1 for s in (1, 2, 4))
    f = full[rows][:, :, (a, b, c)]
    u = f[:, 0] + z[:, None]*f[:, 4]
    v = f[:, 1] + z[:, None]*f[:, 5]
    w = f[:, 2] + z[:, None]*f[:, 6]
    t = f[:, 3]
    # x = -(u[0]+w[0] y)/(v[0]+t[0] y). The other rows give quadratics in y.
    constant = u[:, 1:]*v[:, :1] - v[:, 1:]*u[:, :1]
    linear = (w[:, 1:]*v[:, :1] + u[:, 1:]*t[:, :1]
              - t[:, 1:]*u[:, :1] - v[:, 1:]*w[:, :1])
    quadratic = w[:, 1:]*t[:, :1] - t[:, 1:]*w[:, :1]
    # Recover from both rows and deduplicate to handle near-parallel equations.
    scale = np.maximum.reduce((abs(constant), abs(linear), abs(quadratic)))
    scale = np.where(scale > 0, scale, 1.)
    aa, bb, cc = quadratic/scale, linear/scale, constant/scale
    disc = bb*bb - 4*aa*cc
    q = -0.5 * (bb + np.copysign(np.sqrt(np.maximum(disc, 0.)), bb))
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        y = np.concatenate((q/aa, cc/q), axis=1)
        valid = np.concatenate(((aa != 0) & (disc >= 0), (q != 0) & (disc >= 0)), axis=1)
        x = -(u[:, :1] + w[:, :1]*y) / (v[:, :1] + t[:, :1]*y)
        good = valid & np.isfinite(x) & np.isfinite(y) & (x > 0) & (y > 0)
    ii, jj = np.nonzero(good)
    roots = np.ones((len(ii)+len(rates), 3))
    root_rows = np.concatenate((rows[ii], np.arange(len(rates))))
    roots[:len(ii), (a, b, c)] = np.column_stack((x[ii, jj], y[ii, jj], z[ii]))
    return root_rows, roots


def screen_roots(columns, rates, rows, roots):
    """Polish in log concentrations, then require small residual and regular Jacobian."""
    exponent = np.asarray(EXPONENTS)
    coeff = (rates[rows, :, None] * np.asarray(columns)[None, :, :]).transpose(0, 2, 1)
    logs = np.log(roots)

    def scaled_field(values):
        log_mono = values @ exponent.T
        mono = np.exp(log_mono - log_mono.max(axis=1, keepdims=True))
        terms = coeff * mono[:, None, :]
        scale = abs(terms).sum(axis=2)
        terms /= np.maximum(scale[:, :, None], np.finfo(float).tiny)
        return terms.sum(axis=2), terms @ exponent

    for _ in range(5):
        residual, jac = scaled_field(logs)
        u, singular, vh = np.linalg.svd(jac)
        inverse = np.where(singular > 1e-14, singular, np.inf)
        step = (vh.transpose(0, 2, 1) @ ((u.transpose(0, 2, 1) @ residual[:, :, None])
                                        / inverse[:, :, None]))[:, :, 0]
        keep = np.max(abs(step), axis=1) <= 1
        logs[keep] -= step[keep]
    residual, jac = scaled_field(logs)
    singular = np.linalg.svd(jac, compute_uv=False)
    valid = np.flatnonzero((np.max(abs(residual), axis=1) < 2e-10) & (singular[:, -1] > 1e-10))
    groups = [[] for _ in rates]
    for i in valid:
        group = groups[rows[i]]
        if all(np.max(abs(logs[i]-r)) > 2e-6 for r in group):
            group.append(logs[i])
    return groups


def reactions_for(network, rates):
    def species(mask):
        return [name for i, name in enumerate("ABC") if mask & (1 << i)]

    return [{"reactant": species(s), "product": species(p), "rate": str(rate)}
            for s, p, rate in zip(SOURCES, network, rates)]


def verify_candidate(network, rates):
    import sympy as sp

    sys.path.insert(0, str(PROJECT / "search/inverse"))
    from verify_witness import verify_reactions

    # Rational rates may be independently rounded because simple roots persist
    # in the full positive rate space. The replay checks the actual rational ODE.
    rational = [Fraction(float(rate)).limit_denominator(10**13) for rate in rates]
    if min(rational) <= 0:
        return None
    report = verify_reactions(reactions_for(network, rational))
    t = sp.Symbol("t")
    for root in report["roots"]:
        factor = sp.Poly(root["eliminant_factor"], t, domain=sp.QQ)
        bounds = tuple(map(sp.Rational, root["t_interval"]))
        root["sturm_count_in_interval"] = int(factor.count_roots(*bounds))
        assert root["sturm_count_in_interval"] == 1
    return report


def screen(result, samples, targeted, seed):
    rng = np.random.default_rng(seed)
    targeted_rng = np.random.default_rng(seed + 1)
    summary = Counter()
    exact_witnesses = []
    candidates = []
    total = 0
    for row in result["survivors"]:
        network, _, universe, cross_count, _, degree = row
        if degree != 5:
            row.extend((None, None, None))
            continue
        columns = tuple(COLUMN[s][p] for s, p in enumerate(network))
        projections = [(indices, eliminant(columns, indices)) for indices in PROJECTIONS]
        usable = [(indices, coeff) for indices, coeff in projections if any(coeff)]
        assert usable
        rays = kernel_rays(columns)
        obstruction, certificate = None, None
        for axis, (_, coeff) in enumerate(projections):
            if any(coeff) and not permits_alternation(coeff):
                obstruction, certificate = "coefficient_sign", [axis]
                break
        if obstruction is None and (certificate := incompatible_coefficients(projections)):
            obstruction = "pair_certificate"
        if obstruction is None and (certificate := kernel_quartic_excluded(projections, rays)):
            obstruction = "kernel_quartic"

        vertices = np.asarray(rays, dtype=float)
        vertices /= vertices.sum(axis=1, keepdims=True)
        rates = sample_rates(vertices, samples, rng)
        if obstruction is None:
            summary["targeted_orbits"] += 1
            if targeted:
                extra = sample_rates(vertices, targeted+1, targeted_rng)[1:]
                rates = np.concatenate((rates, extra))
            if certificate := monomial_certificate(projections):
                obstruction = "monomial_certificate"
        total += len(rates)
        # Prefer projections with all coefficient slots and stronger formal support.
        indices, coeff = max(usable, key=lambda item: (sum(map(bool, item[1])), sum(map(len, item[1]))))
        polynomials = evaluate_eliminant(coeff, rates)
        rows, roots = reconstruct(columns, indices, rates, polynomials)
        groups = screen_roots(columns, rates, rows, roots)
        counts = [len(group) for group in groups]
        maximum = max(counts)
        row.extend((maximum, obstruction, certificate))
        summary[f"max_{maximum}"] += 1
        summary[f"u{universe}_cross{cross_count}_max{maximum}"] += 1
        summary[obstruction or "unresolved"] += 1
        summary[f"u{universe}_{obstruction or 'unresolved'}"] += 1
        if obstruction is None:
            summary[f"unresolved_raw_max_{maximum}"] += 1
        if maximum >= 4:
            verified = None
            best_report = None
            best_index = counts.index(maximum)
            sample = {"products": network, "rates": rates[best_index].tolist(),
                      "roots": np.exp(groups[best_index]).tolist(), "obstruction": obstruction,
                      "axis": next(i for i in range(3) if indices[4] == 1 << i)}
            if maximum >= 5:
                print("Numerical five-root candidate", sample, flush=True)
            for idx in sorted(range(len(counts)), key=lambda i: -counts[i]):
                if counts[idx] < 4 or (best_report is not None and counts[idx] < 5):
                    break
                report = verify_candidate(network, rates[idx])
                if report is None:
                    continue
                count = report["num_positive_nondegenerate"]
                verified = max(verified or 0, count)
                if count >= 4 and (best_report is None or count > best_report["num_positive_nondegenerate"]):
                    best_report = report
                if count >= max(4, maximum):
                    break
            if best_report is not None:
                exact_witnesses.append(best_report)
                if verified >= 5:
                    print("Verified rational five-root candidate", best_report["reactions"], flush=True)
                (RUN / "certified_candidates.json").write_text(json.dumps(exact_witnesses, indent=2) + "\n")
            sample["verified_positive_at_rationalized_rates"] = verified
            candidates.append(sample)
            if verified is not None and verified >= 4:
                summary[f"exact_witness_orbits_{verified}"] += 1

    result["columns"].extend(("screen_max_positive", "exact_sign_obstruction", "sign_certificate"))
    result["screen"] = {
        "seed": seed, "samples_per_orbit": samples, "targeted_samples_per_unresolved_orbit": targeted,
        "total_samples": total, "counts": dict(sorted(summary.items())),
        "verified_positive_counts": [report["num_positive_nondegenerate"] for report in exact_witnesses],
    }
    (RUN / "screen_top.json").write_text(json.dumps(candidates, indent=2) + "\n")


def exact_degree_audit(result):
    """Cross-check 32 strata-spaced fibers with rational torus Gröbner bases."""
    import sympy as sp

    x, y, z, t = variables = sp.symbols("x y z t")
    monomials = tuple(sp.prod(v**e for v, e in zip((x, y, z), r)) for r in EXPONENTS)
    checked = {}
    for degree in (2, 3, 4, 5):
        stratum = [row for row in result["survivors"] if row[5] == degree]
        sampled = (stratum[j*(len(stratum)-1)//7] for j in range(8))
        for row in sampled:
            network = row[0]
            columns = tuple(COLUMN[s][p] for s, p in enumerate(network))
            for rates in ((2, 3, 5, 7, 11, 13, 17), (31, 7, 53, 11, 23, 19, 37)):
                field = [sum(k*c[i]*m for k, c, m in zip(rates, columns, monomials)) for i in range(3)]
                basis = sp.groebner([*field, t*x*y*z-1], *variables, domain=sp.QQ, order="grevlex")
                if not basis.is_zero_dimensional:
                    continue
                leading = [p.LM(order=basis.order).exponents for p in basis.polys]
                standard = {(0,)*4}
                stack = [(0,)*4]
                while stack:
                    exponent = stack.pop()
                    for i in range(4):
                        candidate = exponent[:i] + (exponent[i]+1,) + exponent[i+1:]
                        if candidate in standard or any(
                            all(a >= b for a, b in zip(candidate, v)) for v in leading
                        ):
                            continue
                        standard.add(candidate)
                        stack.append(candidate)
                if len(standard) == degree:
                    break
            else:
                raise ArithmeticError(f"Exact degree audit failed for {network}, expected {degree}")
            checked[str(degree)] = checked.get(str(degree), 0) + 1
    return checked


def command_line():
    prefix = [f"OPENBLAS_NUM_THREADS={os.environ['OPENBLAS_NUM_THREADS']}"] if "OPENBLAS_NUM_THREADS" in os.environ else []
    return shlex.join([*prefix, "python3", "-B", *sys.argv])


def write_catalog(result):
    # One physical line per row keeps a large table compact and diffable.
    survivors = result["survivors"]
    metadata = {k: v for k, v in result.items() if k != "survivors"}
    header = json.dumps(metadata, indent=2)[:-2]
    rows = ",\n".join("  " + json.dumps(row, separators=(",", ":")) for row in survivors)
    CATALOG.parent.mkdir(parents=True, exist_ok=True)
    temporary = CATALOG.with_suffix(".json.tmp")
    temporary.write_text(header + ',\n  "survivors": [\n' + rows + '\n  ]\n}\n')
    temporary.replace(CATALOG)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=0, help="kernel samples per degree-five orbit")
    parser.add_argument("--seed", type=int, default=504127)
    parser.add_argument("--targeted", type=int, default=0, help="extra samples for each unresolved orbit")
    args = parser.parse_args()
    if min(args.samples, args.targeted) < 0 or (args.targeted and not args.samples):
        parser.error("sample counts must be nonnegative and --targeted requires --samples")
    result = enumerate_funnel()
    result["rational_torus_degree_checks"] = exact_degree_audit(result)
    RUN.mkdir(parents=True, exist_ok=True)
    if args.samples:
        screen(result, args.samples, args.targeted, args.seed)
    write_catalog(result)
    summary = {key: value for key, value in result.items() if key != "survivors"}
    print(json.dumps(summary, indent=2), flush=True)
    write_manifest(RUN, project=PROJECT.name, track="m7/s7 algebraic funnel and kernel screen",
                   command=command_line(), seed=args.seed if args.samples else None, summary=summary)


if __name__ == "__main__":
    main()
