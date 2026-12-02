#!/usr/bin/env python3
"""Exclude four nondegenerate positive steady states with six reactions.

Use Python 3.10+ and SymPy. Both modes run the exact enumeration and
the five-source check. The default run regenerates the certificates.
--replay checks the saved certificates directly over the rationals.
Both modes print a JSON summary.

See EXCLUSION_GUIDE.md at the release root for the certificate conventions.

The certificate file stores [omitted source, products, summands] per orbit.
Each summand records an inequality name, the exponents of p and q in its
monomial multiplier, and a positive rational weight. The inequality name
gives the projection axis (A=0, B=1, C=2), the test and coefficient index.

Species masks use A=1, B=2, C=4. Each six-source network has one reaction
per source, and the products are listed in increasing source order. U49
allows all products, and U42 omits the product ABC. An orbit of supports
is represented by the omission 0, A or AB. Its stabilizer acts on products.
The cross-production filter splits the remaining networks into two groups,
and the same exact exclusion also covers the zero-or-one group.

A nondegenerate steady state needs stoichiometric rank three since the
Jacobian factors through the stoichiometric matrix N. It also needs a
strictly positive vector in ker N, namely its vector of reaction fluxes.
The mixed volume bounds isolated complex torus roots for all coefficient
choices (Li and Wang, The BKK Root Count in C^n, Theorem 1.1,
https://www.math.kth.se/math/GRU/2007.2008/SF2716/PAPERS/BKK.Li.pdf).
By monotonicity the common support obtained by omitting a pair gives
mixed volume at most three.

At fixed positive coordinate t, write the field as M(t)(1,u,v,uv)^T.
The signed maximal minors D_i of M give E(t)=D_0 D_3-D_1 D_2.
At rank three, at most one positive root projects to t. At rank two,
the projective kernel line meets the quadric X_0 X_3=X_1 X_2 in at most
two points. A line contained in the quadric gives a curve of zeros at any
positive point on it, making its Jacobian singular. At rank two all the
minors vanish, so E has a root of multiplicity at least two. At rank at
most one the two Jacobian columns for u,v span at most one dimension.
Consequently four regular positive steady states force four positive
roots counted with multiplicity in every nonzero E, after removing powers
of t. An E that is symbolically nonzero can be taken nonzero at the rates
under consideration by an arbitrarily small positive rate perturbation,
which preserves the four regular positive states in disjoint neighborhoods.

Coordinate scaling and uniform positive scaling of the field set the rates
at four affinely independent sources to one. Solving for the scaling in
logarithms leaves two positive rates p,q. This preserves positive roots,
Jacobian nonsingularity, and the determinant sign (via J_f(Sv)S/sigma,
though individual eigenvalues need not scale by a common factor).
The projection bounds count roots with multiplicity as above. A degree-four
projection with four positive roots has strict alternating signs and obeys
Newton's inequalities for its absolute coefficients. Each certificate is a
positive rational sum of monomial multiples of these necessary inequalities.
The sum is coefficientwise nonpositive, with at least one negative term in
the sum or one strict inequality among the summands.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, gcd
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

import sympy as sp
from sympy.polys.rings import ring
from sympy.solvers.simplex import linprog

CERTIFICATES = Path(__file__).with_name("m6_s6_certs.json")
CUBE = tuple(tuple((mask >> i) & 1 for i in range(3)) for mask in range(8))
OMISSIONS = {0: "omit_zero", 1: "omit_singleton", 3: "omit_pair"}
ACTIONS = tuple(
    tuple(sum(point[i] << perm[i] for i in range(3)) for point in CUBE)
    for perm in permutations(range(3))
)
COLUMNS = {
    (source, target): tuple(b - a for a, b in zip(CUBE[source], CUBE[target]))
    for source in range(7) for target in range(8) if source != target
}
TRIPLES = tuple(combinations(range(6), 3))
FILTER_GROUPS = ("at_least_two_cross", "zero_or_one_cross")
FILTER_STAGES = ("entered", "mixed_volume_four", "degree_excluded", "sign_excluded", "certificates")


def require(condition, details):
    if not condition:
        raise ValueError(details)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def source_masks(omitted):
    return tuple(s for s in range(7) if s != omitted)


@cache
def stabilizer(omitted):
    sources = source_masks(omitted)
    return tuple(
        (mapping, tuple(sources.index(mapping.index(s)) for s in sources))
        for mapping in ACTIONS[1:] if mapping[omitted] == omitted
    )


def is_canonical(targets, actions):
    return all(targets <= tuple(mapping[targets[i]] for i in indices) for mapping, indices in actions)


def orbit_representatives(omitted):
    sources = source_masks(omitted)
    actions = stabilizer(omitted)
    for targets in product(*(tuple(p for p in range(8) if p != s) for s in sources)):
        if is_canonical(targets, actions):
            yield targets


def burnside_count(omitted, product_count):
    """Independent orbit count under the stabilizer of the omitted source."""
    fixed_counts = []
    for mapping in ACTIONS:
        if mapping[omitted] != omitted:
            continue
        unused = set(source_masks(omitted))
        fixed = 1
        while unused:
            source = point = min(unused)
            length = 0
            while point in unused:
                unused.remove(point)
                length += 1
                point = mapping[point]
            power = list(range(product_count))
            for _ in range(length):
                power = [mapping[target] for target in power]
            fixed *= sum(p != source and p == image for p, image in enumerate(power))
        fixed_counts.append(fixed)
    quotient, remainder = divmod(sum(fixed_counts), len(fixed_counts))
    require(remainder == 0, fixed_counts)
    return quotient


DIRECTIONS = tuple(sorted(set(COLUMNS.values())))
DIRECTION_BITS = {v: 1 << i for i, v in enumerate(DIRECTIONS)}


def normals(directions):
    result = set()
    for a, b in combinations(directions, 2):
        normal = cross(a, b)
        if any(normal):
            divisor = gcd(*normal)
            normal = tuple(n // divisor for n in normal)
            result.update((normal, tuple(-n for n in normal)))
    return tuple(sorted(result))


def direction_mask(vectors):
    mask = 0
    for vector in vectors:
        mask |= DIRECTION_BITS[vector]
    return mask


NEGATIVE = tuple(sorted({
    direction_mask(v for v in DIRECTIONS if dot(n, v) < 0)
    for n in normals(DIRECTIONS)
}))
OUTSIDE_PLANE = {
    (a, b): direction_mask(v for v in DIRECTIONS if dot(cross(a, b), v))
    for a in DIRECTIONS for b in DIRECTIONS
}
FACET_NORMALS = normals({sub(a, b) for a in CUBE[:7] for b in CUBE[:7]})


@cache
def positive_kernel(bits):
    """A nonzero full-rank dual cone has an extreme ray along a cross product."""
    return all(bits & negative for negative in NEGATIVE)


def support_mask(columns, sources, axis):
    return sum(1 << s for s, column in zip(sources, columns) if column[axis])


@cache
def support_face(mask, normal):
    points = [p for j, p in enumerate(CUBE[:7]) if mask & (1 << j)]
    height = max(dot(p, normal) for p in points)
    face = [p for p in points if dot(p, normal) == height]
    anchor = face[0]
    offsets = tuple(sub(p, anchor) for p in face) if len(face) > 1 else ()
    return anchor, offsets


def face_hull(face, normal):
    drop = max(range(3), key=lambda axis: abs(normal[axis]))
    a, b = (axis for axis in range(3) if axis != drop)
    points = sorted(face, key=lambda p: (p[a], p[b]))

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

    return chain(points)[:-1] + chain(reversed(points))[:-1]


@cache
def twice_area_vector(normal, faces):
    """Outward-oriented sum of triangle cross products for a Minkowski face."""
    vertices = {(0, 0, 0)}
    for offsets in faces:
        vertices = {add(p, q) for p in vertices for q in offsets}
    if len(vertices) < 3:
        return (0, 0, 0)
    p, *hull = face_hull(vertices, normal)
    triangles = [cross(sub(q, p), sub(r, p)) for q, r in zip(hull, hull[1:])]
    if not triangles:
        return (0, 0, 0)
    area = tuple(map(sum, zip(*triangles)))
    return area if dot(area, normal) > 0 else tuple(-a for a in area)


@cache
def six_volume(masks):
    """Six times Euclidean volume of a Minkowski sum, using integer facets."""
    if not all(masks):
        return 0
    total = 0
    # Every facet is perpendicular to two independent directions drawn from
    # the exponent differences of the summands. Opposite orientations cancel
    # if the sum is two-dimensional.
    for normal in FACET_NORMALS:
        anchors, offsets = zip(*(support_face(mask, normal) for mask in masks))
        faces = tuple(sorted(face for face in offsets if face))
        if not faces or (len(faces) == 1 and len(faces[0]) == 2):
            continue
        area = twice_area_vector(normal, faces)
        # The offsets lie in the plane through the origin perpendicular to
        # the normal. The sum of anchors translates that plane into place.
        total += dot(tuple(map(sum, zip(*anchors))), area)
    return total


@cache
def mixed_volume(masks):
    volume = sum(
        (-1)**(3-size) * sum(six_volume(parts) for parts in combinations(masks, size))
        for size in (1, 2, 3)
    )
    require(volume >= 0 and volume % 6 == 0, (masks, volume))
    return volume // 6


def common_volume(sources):
    return mixed_volume((sum(1 << source for source in sources),) * 3)


def five_source_check():
    """Certify the sharper two-root bound on the exceptional five-source support.

    With at most four sources, full rank and a positive kernel require four
    columns. Their kernel is a line, so two positive roots would have
    proportional monomials. Affine spanning and logarithms give uniqueness.
    A missing affine direction instead gives a curve of steady states.

    The five-source common mixed volume is at most two outside one orbit.
    On its representative, absorb rates into the coefficient matrix and
    perturb within the entrywise zero-one sign constraints so all entries
    and all three-column minors are nonzero. Positive regular states persist.
    The positive projective kernel is then parametrized by L+tR for t>0,
    with two nonnegative extreme rays L,R. Nonvanishing minors imply each
    ray has exactly one zero coordinate, and the complementary projections
    onto any pair of coordinates are invertible. Thus the slopes L_i/R_i
    are distinct, including one zero and one infinity.

    Taking logs reduces the monomial image to H(t)=prod_i (L_i+tR_i)^c_i=1,
    where c spans the affine dependence. In each row the weighted sums of
    (L_i,R_i) over positive and negative entries agree, so the open slope
    ranges overlap. For each admissible order, expand H'/H after clearing
    the positive denominator. The finite slopes are 0 and the cumulative
    positive gaps d1,d2,d3. Each projective flux in the monomial image
    lifts uniquely by affine spanning. Descartes gives at most one critical
    point, so Rolle gives at most two positive roots of H=1.
    """
    sources = (0, 1, 3, 5, 6)
    volumes = {s: common_volume(s) for s in combinations(range(7), 5)}
    exceptional = {s for s, volume in volumes.items() if volume == 3}
    require(exceptional == {tuple(sorted(mapping[r] for r in sources)) for mapping in ACTIONS},
            "Unexpected five-source supports of mixed volume three")
    require(max(volumes.values()) == 3, volumes)
    circuit = (-1, 2, -1, -1, 1)
    require(sum(circuit) == 0 and all(
        sum(c * CUBE[s][axis] for s, c in zip(sources, circuit)) == 0 for axis in range(3)
    ), "Invalid affine circuit")
    groups = [
        ([j for j, s in enumerate(sources) if not CUBE[s][axis]],
         [j for j, s in enumerate(sources) if CUBE[s][axis]])
        for axis in range(3)
    ]
    ring4, t, d1, d2, d3 = ring("t,d1,d2,d3", sp.ZZ)
    factors = (t, t+d1, t+d1+d2, t+d1+d2+d3)
    terms = tuple(sp.prod(f for j, f in enumerate(factors) if i != j) for i in range(4))
    orders = 0
    for order in permutations(range(5)):
        position = {j: i for i, j in enumerate(order)}
        if not all(
            min(position[j] for j in a) < max(position[j] for j in b)
            and min(position[j] for j in b) < max(position[j] for j in a)
            for a, b in groups
        ):
            continue
        orders += 1
        derivative = sum((circuit[j] * term for j, term in zip(order, terms)), ring4.zero)
        require(derivative and max(m[0] for m in derivative) == 3, order)
        signs = []
        for power in range(4):
            options = {1 if c > 0 else -1 for m, c in derivative.items() if m[0] == power}
            signs.append(options | {0} if len(options) != 1 else options)
        for sequence in product(*signs):
            nonzero = tuple(s for s in sequence if s)
            require(sum(a != b for a, b in zip(nonzero, nonzero[1:])) <= 1, order)
    require(orders == 48, orders)
    return {"supports": len(volumes), "volume_three": len(exceptional), "slope_orders": orders,
            "positive_root_upper_bound": 2}


@cache
def projection_groups(omitted, axis):
    """Groups for the Segre coordinates (1,u,v,uv) at fixed t."""
    sources = source_masks(omitted)
    u, v = (i for i in range(3) if i != axis)
    groups = [[] for _ in range(4)]
    for j, s in enumerate(sources):
        groups[CUBE[s][u] + 2*CUBE[s][v]].append((j, CUBE[s][axis]))
    return tuple(tuple(group) for group in groups)


@cache
def projection_terms(omitted, axis):
    """Rate monomials of the two products of signed maximal minors."""
    groups = projection_groups(omitted, axis)
    minors = [
        [(sum(exp for _, exp in choice), tuple(j for j, _ in choice))
         for choice in product(*(group for i, group in enumerate(groups) if i != gone))]
        for gone in range(4)
    ]
    return [
        (degree_a + degree_b, tuple(sorted(a + b)), a, b, sign)
        for i, j, sign in ((0, 3, -1), (1, 2, 1))
        for degree_a, a in minors[i] for degree_b, b in minors[j]
    ]


def eliminant(omitted, axis, determinants):
    """Return E(t)=D0 D3-D1 D2, after dropping common powers of t."""
    coefficients = [Counter() for _ in range(6)]
    for degree, monomial, a, b, sign in projection_terms(omitted, axis):
        coefficients[degree][monomial] += sign * determinants[a] * determinants[b]
    coefficients = [{m: c for m, c in terms.items() if c} for terms in coefficients]
    occupied = [i for i, terms in enumerate(coefficients) if terms]
    if not occupied:
        return ()
    return tuple(coefficients[occupied[0]:occupied[-1]+1])


@cache
def free_rate_indices(omitted):
    """Choose four affinely independent exponents to normalize by scaling."""
    sources = source_masks(omitted)
    for j, k, l in combinations(range(1, 6), 3):
        a, b, c = (sub(CUBE[sources[i]], CUBE[sources[0]]) for i in (j, k, l))
        if dot(a, cross(b, c)):
            return tuple(i for i in range(6) if i not in (0, j, k, l))
    raise ValueError("Source support has deficient affine rank")


R, _, _ = ring("p,q", sp.QQ)


def normalized_coefficients(omitted, projections):
    free_p, free_q = free_rate_indices(omitted)
    for coefficients in projections:
        result = []
        for coef in coefficients:
            terms = Counter()
            for monomial, value in coef.items():
                terms[(monomial.count(free_p), monomial.count(free_q))] += value
            result.append(R.from_dict({m: c for m, c in terms.items() if c}))
        yield tuple(result)


def direct_projections(omitted, columns):
    """Independently reconstruct the normalized projections for replay."""
    ring3, t, rate_p, rate_q = ring("t,p,q", sp.QQ)
    first, second = free_rate_indices(omitted)
    rates = [ring3.one] * 6
    rates[first], rates[second] = rate_p, rate_q
    for axis in range(3):
        matrix_columns = [
            tuple(sum((columns[j][i] * rates[j] * t**power for j, power in group), ring3.zero)
                  for i in range(3))
            for group in projection_groups(omitted, axis)
        ]
        d = []
        for i in range(4):
            a, b, c = matrix_columns[:i] + matrix_columns[i+1:]
            d.append((-1)**i * dot(a, cross(b, c)))
        eliminant = d[0]*d[3] - d[1]*d[2]
        if not eliminant:
            yield ()
            continue
        degrees = [m[0] for m in eliminant]
        yield tuple(R.from_dict({m[1:]: c for m, c in eliminant.items() if m[0] == degree})
                    for degree in range(min(degrees), max(degrees) + 1))


def trim(polynomial):
    """Divide by the largest common monomial, positive on p,q > 0."""
    if not polynomial:
        return polynomial
    minimum = tuple(map(min, zip(*polynomial)))
    return R.from_dict({sub(m, minimum): c for m, c in polynomial.items()})


def necessary_inequalities(projections):
    tests = {}
    for axis, coeff in enumerate(projections):
        if not coeff:
            continue
        require(len(coeff) == 5, (axis, coeff))
        leading_signs = {1 if c > 0 else -1 for c in coeff[-1].values()}
        require(len(leading_signs) == 1, (axis, coeff))
        sign = next(iter(leading_signs))
        positive = [(-1)**i * sign * c for i, c in enumerate(coeff)]
        for i, c in enumerate(positive[:-1]):
            tests[f"{axis}:coefficient:{i}"] = trim(c), True
        for i in range(1, 4):
            lhs = comb(4, i-1) * comb(4, i+1) * positive[i]**2
            rhs = comb(4, i)**2 * positive[i-1] * positive[i+1]
            tests[f"{axis}:newton:{i}"] = trim(lhs - rhs), False
    return tests


def nonpositive(polynomial, strict):
    return all(c <= 0 for c in polynomial.values()) and (strict or bool(polynomial))


def shift(polynomial, exponents):
    return R.from_dict({add(m, exponents): c for m, c in polynomial.items()})


def pair_certificate(tests):
    mixed = {}
    for name, (polynomial, strict) in tests.items():
        if nonpositive(polynomial, strict):
            return [[name, (0, 0), "1"]]
        if any(c < 0 for c in polynomial.values()):
            mixed[name] = (polynomial, strict)
    for (left_name, (left, left_strict)), (right_name, (right, right_strict)) in combinations(mixed.items(), 2):
        left_positive = {m: c for m, c in left.items() if c > 0}
        right_negative = {m: c for m, c in right.items() if c < 0}
        right_positive = {m: c for m, c in right.items() if c > 0}
        if len(left_positive) > len(right_negative) or len(right_positive) > len(left) - len(left_positive):
            continue
        pivot = next(iter(left_positive))
        for negative_monomial in right_negative:
            offset = sub(pivot, negative_monomial)
            matched = [right_negative.get(sub(m, offset), 0) for m in left_positive]
            if not all(matched):
                continue
            multiplier = max(-c / v for c, v in zip(left_positive.values(), matched))
            left_offset = tuple(max(0, -n) for n in offset)
            right_offset = add(left_offset, offset)
            value = shift(left, left_offset) + multiplier * shift(right, right_offset)
            if nonpositive(value, left_strict or right_strict):
                return [[left_name, left_offset, "1"], [right_name, right_offset, str(multiplier)]]
    return None


def linear_certificate(tests):
    """Find rational weights for monomial multiples of necessary inequalities."""
    columns = [
        (name, exponents, shift(poly, exponents), strict)
        for name, (poly, strict) in tests.items()
        if any(c < 0 for c in poly.values())
        for exponents in ((0, 0), (0, 1), (1, 0))
    ]
    monomials = sorted({m for _, _, poly, _ in columns for m in poly})
    matrix = [[poly.get(m, 0) for _, _, poly, _ in columns] for m in monomials]
    # The zero vector is feasible. With nonpositive coefficients, a negative
    # objective certifies a strict summand or a strictly negative coefficient.
    matrix.append([1] * len(columns))
    objective = [sum(poly.values()) - strict for _, _, poly, strict in columns]
    minimum, weights = linprog([objective], matrix, [0] * len(monomials) + [1])
    if minimum >= 0:
        return None
    return [[name, exponent, str(w)] for (name, exponent, _, _), w in zip(columns, weights) if w]


def primitive_certificate(certificate):
    weights = [sp.Rational(weight) for _, _, weight in certificate]
    denominator = sp.ilcm(1, *(w.q for w in weights))
    integers = [int(denominator * w) for w in weights]
    divisor = gcd(*integers)
    return [[name, list(exponents), str(w // divisor)]
            for (name, exponents, _), w in zip(certificate, integers)]


def verify_certificate(tests, certificate, network):
    value = R.zero
    strict = False
    for name, exponents, multiplier in certificate:
        weight = sp.Rational(multiplier)
        require(weight > 0 and len(exponents) == 2
                and all(type(i) is int and i >= 0 for i in exponents), (network, name))
        inequality, is_strict = tests[name]
        value += R.domain.convert(weight) * shift(inequality, exponents)
        strict |= is_strict
    require(nonpositive(value, strict), ("Invalid rational certificate", network, str(value)))


def determinants_for(columns):
    table = {}
    for i, j, k in TRIPLES:
        value = dot(columns[i], cross(columns[j], columns[k]))
        table[i, j, k] = table[j, k, i] = table[k, i, j] = value
        table[i, k, j] = table[k, j, i] = table[j, i, k] = -value
    return table


def count_orbit(table, stage, u42):
    table[stage][0] += 1
    table[stage][1] += u42


def cross_group(sources, targets):
    count = sum(s.bit_count() == 2 and bool(t & (7 ^ s)) for s, t in zip(sources, targets))
    return FILTER_GROUPS[count < 2]


def newton_supports(columns, sources):
    return tuple(sorted(support_mask(columns, sources, axis) for axis in range(3)))


def enumerate_networks():
    counts = {}
    residual = []
    for omitted, label in OMISSIONS.items():
        stages = {name: [0, 0] for name in ("enumerated", "rank_three", "positive_kernel")}
        stages.update({group: {stage: [0, 0] for stage in FILTER_STAGES} for group in FILTER_GROUPS})
        sources = source_masks(omitted)
        ceiling = common_volume(sources)
        require(ceiling == (3 if omitted == 3 else 4), (omitted, ceiling))
        for targets in orbit_representatives(omitted):
            u42 = 7 not in targets
            count_orbit(stages, "enumerated", u42)
            columns = tuple(COLUMNS[s, t] for s, t in zip(sources, targets))
            directions = direction_mask(columns)
            if not any(OUTSIDE_PLANE[columns[0], v] & directions for v in columns[1:]):
                continue
            count_orbit(stages, "rank_three", u42)
            if not positive_kernel(directions):
                continue
            count_orbit(stages, "positive_kernel", u42)
            group = stages[cross_group(sources, targets)]
            count_orbit(group, "entered", u42)
            if ceiling < 4:
                continue
            masks = newton_supports(columns, sources)
            volume = mixed_volume(masks)
            require(volume <= ceiling, (masks, volume, ceiling))
            if volume < 4:
                continue
            count_orbit(group, "mixed_volume_four", u42)
            determinants = determinants_for(columns)
            projected = tuple(eliminant(omitted, axis, determinants) for axis in range(3))
            require(any(projected) and all(len(c) <= 5 for c in projected), (omitted, targets))
            if any(c and len(c) < 5 for c in projected):
                count_orbit(group, "degree_excluded", u42)
                continue
            if any(c and not any(
                all(any(sign * (-1)**i * value > 0 for value in coef.values())
                    for i, coef in enumerate(c))
                for sign in (1, -1)
            ) for c in projected):
                count_orbit(group, "sign_excluded", u42)
                continue
            residual.append((omitted, targets, projected))
            count_orbit(group, "certificates", u42)
        require(stages["enumerated"] == [burnside_count(omitted, 8), burnside_count(omitted, 7)], stages)
        counts[label] = stages
    return counts, residual


def regenerate(counts, residual, five_source):
    proofs = []
    for omitted, targets, projections in residual:
        tests = necessary_inequalities(normalized_coefficients(omitted, projections))
        certificate = pair_certificate(tests) or linear_certificate(tests)
        require(certificate, ("Unresolved orbit", omitted, targets))
        proofs.append([omitted, list(targets), primitive_certificate(certificate)])
    return {
        "schema": 1,
        "count_order": ["U49", "U42"],
        "five_sources": five_source,
        "counts": counts,
        "certificates": proofs,
    }


def verify_archive(archive, counts, residual, five_source):
    require(archive["schema"] == 1 and archive["count_order"] == ["U49", "U42"], "Unknown schema")
    require(archive["five_sources"] == five_source, "Five-source calculation mismatch")
    require(archive["counts"] == counts, "Orbit counts differ from the exact enumeration")
    archived_orbits = [(omitted, tuple(targets)) for omitted, targets, _ in archive["certificates"]]
    require(archived_orbits == [(omitted, targets) for omitted, targets, _ in residual],
            "Certificate orbits differ from the exact enumeration")
    for (omitted, targets), (_, _, certificate) in zip(archived_orbits, archive["certificates"]):
        sources = source_masks(omitted)
        columns = tuple(COLUMNS[s, t] for s, t in zip(sources, targets))
        tests = necessary_inequalities(direct_projections(omitted, columns))
        verify_certificate(tests, certificate, (omitted, targets))
    return sha256(json.dumps(archived_orbits, separators=(",", ":")).encode()).hexdigest()


def save_archive(archive):
    """Write one certificate per line and replace the archive after verification."""
    header = {key: value for key, value in archive.items() if key != "certificates"}
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=CERTIFICATES.parent, delete=False) as file:
        temporary = Path(file.name)
        try:
            file.write(json.dumps(header, indent=2).removesuffix("\n}"))
            file.write(',\n  "certificates": [\n')
            file.write(",\n".join("    " + json.dumps(row, separators=(",", ":"))
                                  for row in archive["certificates"]))
            file.write("\n  ]\n}\n")
            file.flush()
            temporary.replace(CERTIFICATES)
        finally:
            temporary.unlink(missing_ok=True)


def main():
    start = perf_counter()
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--replay", action="store_true", help="Verify the saved rational certificates")
    args = parser.parse_args()
    five_source = five_source_check()
    counts, residual = enumerate_networks()
    if args.replay:
        archive = json.loads(CERTIFICATES.read_text(encoding="utf-8"))
    else:
        archive = regenerate(counts, residual, five_source)
    digest = verify_archive(archive, counts, residual, five_source)
    if not args.replay:
        save_archive(archive)
    print(json.dumps({
        "mode": "replay" if args.replay else "regenerate",
        "count_order": archive["count_order"],
        "enumerated_orbits": [sum(stages["enumerated"][i] for stages in counts.values()) for i in range(2)],
        "rational_certificates_verified": [
            sum(stages[group]["certificates"][i] for stages in counts.values() for group in FILTER_GROUPS)
            for i in range(2)
        ],
        "certificate_orbit_sha256": digest,
        "nondegenerate_positive_steady_state_upper_bound": 3,
        "five_sources": five_source,
        "counts_by_omitted_source": counts,
        "seconds": round(perf_counter() - start, 3),
    }, indent=2))


if __name__ == "__main__":
    main()
