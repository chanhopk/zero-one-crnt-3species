#!/usr/bin/env python3
"""Exact mixed volume, elimination, and controls for the zero-mixed subclass."""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import json

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
import sympy as sp

from reaction_compression import PROJECT, RUN_DIR, compress
from verify_witness import MONOMIALS, VARIABLES, command_line, verify_reactions, write_json


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def facet_hull(vertices, dropped):
    """Find cyclic facet vertices by an exact planar monotone chain."""
    used = [i for i in range(3) if i != dropped]
    project = lambda v: (v[used[0]], v[used[1]])
    ordered = sorted(vertices, key=project)

    def chain(points):
        hull = []
        for point in points:
            px, py = project(point)
            while len(hull) >= 2:
                ax, ay = project(hull[-2])
                bx, by = project(hull[-1])
                if (bx-ax)*(py-ay) > (by-ay)*(px-ax):
                    break
                hull.pop()
            hull.append(point)
        return hull

    return chain(ordered)[:-1] + chain(reversed(ordered))[:-1]


def volume(vertices):
    """Triangulate supporting faces over the integer lattice with no float hull tests."""
    facets = {}
    ordered = sorted(vertices)
    for a, b, c in combinations(ordered, 3):
        normal = cross(difference(b, a), difference(c, a))
        if not any(normal):
            continue
        offset = dot(normal, a)
        sides = [dot(normal, v)-offset for v in ordered]
        if min(sides) < 0 < max(sides):
            continue
        facets.setdefault(tuple(v for v, sign in zip(ordered, sides) if sign == 0), normal)
    center = tuple(Fraction(sum(v[i] for v in ordered), len(ordered)) for i in range(3))
    six_volume = 0
    for facet, normal in facets.items():
        hull = facet_hull(facet, max(range(3), key=lambda i: abs(normal[i])))
        v0 = difference(hull[0], center)
        for a, b in zip(hull[1:-1], hull[2:]):
            six_volume += abs(dot(v0, cross(difference(a, center), difference(b, center))))
    return six_volume/6


def mixed_volume():
    supports = [tuple(sp.Poly(m, *VARIABLES).monoms()[0] for j, m in enumerate(MONOMIALS) if j != missing)
                for missing in (6, 5, 4)]
    volumes = {}
    for n in (1, 2, 3):
        for subset in combinations(range(3), n):
            summed = {tuple(map(sum, zip(*points))) for points in product(*(supports[i] for i in subset))}
            volumes["".join(str(i+1) for i in subset)] = volume(summed)
    mixed = sum((-1)**(3-len(key))*value for key, value in volumes.items())
    assert mixed == 5
    return {"bkk": int(mixed), "euclidean_volumes_of_minkowski_sums": {k: str(v) for k, v in volumes.items()},
            "supports": supports}


def symbolic_elimination():
    x, y, z = VARIABLES
    a, b, c = [sp.symbols(f"{name}0:7") for name in "abc"]
    numerator = a[0]+a[1]*y+a[2]*z
    denominator = a[4]+a[5]*y+a[6]*z
    f2 = sp.expand((b[0]+b[2]*z-b[4]*y-b[6]*y*z)*denominator + (b[1]-b[5]*y)*numerator)
    f3 = sp.expand((c[0]+c[2]*y-c[4]*z-c[6]*y*z)*denominator + (c[1]-c[5]*z)*numerator)
    a2, a1, a0 = [sp.Poly(p, z) for p in sp.Poly(f2, y).all_coeffs()]
    b2, b1, b0 = [sp.Poly(p, z) for p in sp.Poly(f3, y).all_coeffs()]
    u, v, w = a2*b0-a0*b2, a2*b1-a1*b2, a1*b0-a0*b1
    assert [p.degree() for p in (u, v, w)] == [3, 2, 4]
    leading = sp.factor(u.LC()**2-v.LC()*w.LC())
    d = a[1]*a[6]-a[2]*a[5]
    extra = d*z-a[0]*a[5]+a[1]*a[4]
    z_base = (a[0]*a[5]-a[1]*a[4])/d
    y_base = -(a[4]+a[6]*z_base)/a[5]
    assert sp.cancel(numerator.subs({y: y_base, z: z_base}, simultaneous=True)) == 0
    assert sp.cancel(denominator.subs({y: y_base, z: z_base}, simultaneous=True)) == 0
    assert sp.cancel(leading/d) == sp.expand(-(a[5]*b[6]*c[5]+a[6]*b[5]*c[6]) *
                                     (a[2]*b[6]*c[5]+a[6]*b[2]*c[6]+a[6]*b[6]*c[4]))
    assert [(sp.degree(p, y), sp.degree(p, z)) for p in (f2, f3)] == [(2, 2), (2, 2)]
    return {"cleared_equations": list(map(str, (f2, f3))), "bidegrees_y_z": [[2, 2], [2, 2]],
            "total_degrees": [sp.Poly(p, y, z).total_degree() for p in (f2, f3)],
            "generic_resultant_degree": 6, "extraneous_base_point_factor": str(extra),
            "degree_after_removing_base_point_factor": 5, "resultant_leading_coefficient": str(leading),
            "quotient_leading_coefficient": str(sp.factor(leading/d))}


def signed_control():
    # Cyclically permute the equations of the exact unsigned control.
    # Each row has the six-monomial zero-mixed support with some coefficients zero.
    x, y, z = VARIABLES
    source = (6-2*x-4*y-4*z+4*y*z, 6-4*x-2*y-4*z+4*x*z, 6-4*x-4*y-2*z+4*x*y)
    field = (source[1], source[2], source[0])
    for equation, missing in zip(field, (y*z, x*z, x*y)):
        assert sp.Poly(equation, x, y, z).coeff_monomial(missing) == 0
    for v, w, k, i, j in ((x, y, z, 0, 1), (x, z, y, 0, 2), (y, z, x, 1, 2)):
        assert sp.expand(source[i]-source[j]) == sp.expand((v-w)*(2-4*k))
    half = sp.Rational(1, 2)
    # Equal coordinates give a quadratic. Otherwise two coordinates are 1/2,
    # and the remaining coordinate is determined by a linear equation.
    diagonal = sp.Poly(source[0].subs({y: x, z: x}), x)
    unequal = sp.Poly(source[0].subs({y: half, z: half}), x)
    assert diagonal.real_roots() == [1, 3*half] and unequal.real_roots() == [3*half]
    roots = [(1,)*3, (3*half,)*3] + [tuple(3*half if i == j else half for i in range(3)) for j in range(3)]
    jac = sp.Matrix(field).jacobian(VARIABLES)
    dets = []
    for root in roots:
        sub = dict(zip(VARIABLES, root))
        assert all(eq.subs(sub) == 0 for eq in field)
        dets.append(jac.subs(sub).det())
    assert all(dets)
    return {"ode": list(map(str, field)), "num_positive": 5, "num_positive_nondegenerate": 5,
            "roots": [list(map(str, r)) for r in roots], "det_j": list(map(str, dets))}


def chemical_example():
    rows = [[6, 8, 0, 0, 1, 1, 24], [6, 8, 0, 0, 1, 1, 24],
            [1, 0, 0, 0, 1, sp.Rational(1, 2), sp.Rational(1, 2)]]
    reactions, minima = compress(rows, universe=42)
    report = verify_reactions(reactions)
    assert (report["num_positive"], report["num_positive_nondegenerate"], report["num_stable"]) == (3, 3, 2)
    return dict(report, minimum_support_by_reactant=minima)


def exterior_controls():
    controls = {}
    # For equal coefficients except inflow A, the two negative coordinates on
    # any face equal -sqrt(A). The missing value is A-2*sqrt(A).
    for name, inflow, root, sign in (("two_negative", 1, (1, -2, -2), -1),
                                     ("three_negative", 6, (-sp.Rational(3, 2),)*3, 1)):
        field = sp.Matrix([inflow + (1-u)*sum(v for v in VARIABLES if v != u)-u for u in VARIABLES])
        pair = (0, -sp.sqrt(inflow), -sp.sqrt(inflow))
        values = field.subs(dict(zip(VARIABLES, pair))).applyfunc(sp.simplify)
        assert list(values)[1:] == [0, 0] and sp.sign(values[0]) == sign
        at_root = dict(zip(VARIABLES, root))
        assert list(field.subs(at_root)) == [0, 0, 0]
        det = field.jacobian(VARIABLES).subs(at_root).det()
        assert det != 0
        controls[name] = {"missing_face_value": str(values[0]), "exterior_root": list(map(str, root)),
                          "det_j": str(det)}
    return controls


def main():
    run = RUN_DIR / "zero-mixed"
    report = {"evidence": "T2: Exact Symbolic", "mixed_volume": mixed_volume(),
              "elimination": symbolic_elimination(), "unsigned_control": signed_control(),
              "exterior_root_controls": exterior_controls()}
    example = chemical_example()
    write_json(run / "three_root_example.json", example)
    report["chemical_example"] = {"positive_nondegenerate": 3, "stable": 2, "reactions": len(example["reactions"])}
    write_json(run / "summary.json", report)
    write_manifest(run, project=PROJECT.name, track="zero-mixed algebra", command=command_line(), seed=None,
                   summary=report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
