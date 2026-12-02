#!/usr/bin/env python3
"""Exact real-rootedness obstructions for the final seven-source orbits.

See EXCLUSION_GUIDE.md at the release root for the certificate conventions.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
import random
from math import comb, gcd, lcm
from pathlib import Path
import shlex
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, diags
import sympy as sp
from sympy.polys.rings import ring

import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest
from m7_s7_enumerate import (
    CATALOG, COLUMN, LAB, PROJECT, PROJECTIONS, RUN, PAIRS, dot, cross, eliminant, kernel_rays,
)

OUTPUT = Path(__file__).with_name("m7_s7_close46_certs.json")
RUN = RUN / "close46"
S, p, q, r = ring("p,q,r", sp.ZZ)
RATE_SLOTS = (3, 5, 6)
T = sp.Symbol("t")


def residual_orbits():
    catalog = json.loads(CATALOG.read_text())
    rows = [row for row in catalog["survivors"] if row[5] == 5 and row[7] is None]
    assert Counter(row[2] for row in rows) == {42: 5, 49: 41}
    return [(tuple(row[0]), row[2]) for row in rows]


def trim(poly):
    if not poly:
        return poly
    factors = tuple(map(min, zip(*poly)))
    divisor = gcd(*poly.values())
    return poly.ring.from_dict({
        tuple(a-b for a, b in zip(m, factors)): c//divisor for m, c in poly.items()
    })


def signed_quintics(columns):
    for indices in PROJECTIONS:
        projection = eliminant(columns, indices)
        coefficients = []
        for terms in projection:
            coeff = Counter()
            for mono, value in terms.items():
                coeff[tuple(mono.count(j) for j in RATE_SLOTS)] += value
            coefficients.append(S.from_dict(coeff))
        lead = coefficients[5]
        assert len(lead) == 1
        sign = 1 if next(iter(lead.values())) > 0 else -1
        yield tuple(sign*c for c in coefficients)


def derivative(coeff):
    return tuple(i*coeff[i] for i in range(1, len(coeff)))


def quartic_tests(coeff):
    e, d, c, b, a = coeff
    return (
        3*b*b-8*a*c,
        -64*a**3*e+16*a*a*c*c-16*a*b*b*c+16*a*a*b*d+3*b**4,
    )


@cache
def universal_discriminant(degree):
    coeff = sp.symbols(f"a:{degree+1}")
    poly = sum(k*T**i for i, k in enumerate(coeff))
    return sp.Poly(sp.discriminant(poly, T), *coeff).terms()


def discriminant(coeff):
    R = coeff[0].ring
    degree = len(coeff)-1
    terms = universal_discriminant(degree)
    powers = [[a**i for i in range(max(m[j] for m, _ in terms)+1)] for j, a in enumerate(coeff)]
    return sum((int(c)*sp.prod(powers[j][k] for j, k in enumerate(m)) for m, c in terms), R.zero)


def newton_polynomials(coeff):
    n = len(coeff)-1
    for i in range(1, n):
        yield (
            comb(n,i-1)*comb(n,i+1)*coeff[i]**2
            - comb(n,i)**2*coeff[i-1]*coeff[i+1]
        )


def circuit_quartic(columns, indices, ray_subset):
    """Substitute exact nonnegative kernel generators into the deflated polynomial."""
    R, *weights = ring([f"w{i}" for i in range(len(ray_subset))], sp.ZZ)
    rates = tuple(sum((ray[i]*w for w, ray in zip(weights, ray_subset)), R.zero)
                  for i in range(7))
    origin = eliminant(columns, indices)
    common = Counter(next(iter(origin[5])))
    for term in (term for coeff in origin for term in coeff):
        common &= Counter(term)
    origin = tuple({tuple(sorted((Counter(m)-common).elements())): value for m,value in terms.items()}
                   for terms in origin)
    powers = {}

    def evaluate(m):
        if m not in powers:
            powers[m] = sp.prod(rates[i] for i in m)
        return powers[m]

    coeff = tuple(sum((value*evaluate(m) for m, value in terms.items()), R.zero) for terms in origin)
    assert sum(coeff, R.zero) == 0
    sign = 1 if next(iter(origin[5].values())) > 0 else -1
    return tuple(sign*sum(coeff[i+1:], R.zero) for i in range(5))


def quartic_constraints(coeff, extended):
    for i, c in enumerate(coeff):
        yield f"coefficient_{i}", (-1)**i*c, True
    for i, c in enumerate(newton_polynomials(coeff), 1):
        yield f"newton_{i}", c, False
    yield "quartic_0", 3*coeff[3]**2-8*coeff[4]*coeff[2], False
    if extended:
        yield "quartic_1", quartic_tests(coeff)[1], False
        yield "discriminant", discriminant(coeff), False


def automatically_negative(poly, strict):
    return not any(c > 0 for c in poly.values()) and (strict or any(c < 0 for c in poly.values()))


def check_kernel_tier(columns):
    """Fast whole-cone checks, before subdividing the rate-invariant domain."""
    rays = kernel_rays(columns)
    for axis, indices in enumerate(PROJECTIONS):
        coeff = circuit_quartic(columns, indices, rays)
        # Quartic discriminant has degree up to 36 in the rays. Evaluate it
        # directly on small cones and use the invariant discriminants otherwise.
        for name, pol, strict in quartic_constraints(coeff, extended=len(rays) <= 4):
            if automatically_negative(pol, strict):
                return {"axis": axis, "test": name}
    return None


def kernel_high_order_controls(cases):
    """Find exact positive evaluations for the three high-order sign tests."""
    rng = random.Random(41022)
    controls = {}
    disc_terms = universal_discriminant(4)
    for network, _ in cases:
        columns = columns_for(network)
        rays = kernel_rays(columns)
        axes = []
        for indices in PROJECTIONS:
            symbolic = eliminant(columns,indices)
            sign = 1 if next(iter(symbolic[5].values()))>0 else -1
            witnesses = [None]*3
            for _ in range(900):
                scale = rng.choice((1,4,12,40,100,1000))
                weights = [rng.choice((1,1,2,3,rng.randrange(1,scale+1),scale)) for _ in rays]
                rates = [sum(weight*ray[i] for weight,ray in zip(weights,rays)) for i in range(7)]
                co = [sum(v*sp.prod(rates[j] for j in term) for term,v in coeff.items()) for coeff in symbolic]
                assert sum(co)==0
                quartic = [sign*sum(co[j+1:]) for j in range(5)]
                for i,val in enumerate(quartic_tests(quartic)):
                    if witnesses[i] is None and val>0:
                        witnesses[i] = rates
                if witnesses[2] is None and sum(
                    int(v)*sp.prod(quartic[j]**k for j,k in enumerate(m)) for m,v in disc_terms
                ) > 0:
                    witnesses[2] = rates
                if all(witnesses):
                    break
            assert all(witnesses), (network, indices)
            axes.append(witnesses)
        controls["".join(map(str,network))] = axes
    return controls


def scaled_power_sums(coeff, limit):
    """Power sums of the roots multiplied by the positive leading coefficient."""
    n = len(coeff)-1
    lead = coeff[-1]
    a = [coeff[n-i]*lead**(i-1) for i in range(1,n+1)]
    sums = [n]
    for j in range(1, limit+1):
        value = sum(a[i-1]*sums[j-i] for i in range(1,min(j,n+1)))
        sums.append(-value-j*a[j-1] if j <= n else -value)
    return sums


def projected_minors(columns, indices):
    minors = []
    for omitted in range(4):
        terms = [S.zero for _ in range(4)]
        for selection in product(*(pair for i, pair in enumerate(PAIRS) if i != omitted)):
            i,j,k = (indices[s] for s in selection)
            determinant = (-1)**omitted * dot(columns[i], cross(columns[j], columns[k]))
            rate = sp.prod((p,q,r)[RATE_SLOTS.index(j)] for j in (i,j,k) if j in RATE_SLOTS)
            terms[sum(s >> 2 for s in selection)] += determinant*rate
        minors.append(terms)
    return minors


def inequalities(columns, level):
    """Generate necessary polynomial signs in three independent positive rates."""
    tests = {}
    def put(axis, name, pol, strict=False):
        pol = trim(pol)
        if pol and not all(c >= 0 for c in pol.values()):
            tests[f"{axis}:{name}"] = pol, strict
        elif not pol and strict:
            tests[f"{axis}:{name}"] = pol, strict

    for axis, coeff in enumerate(signed_quintics(columns)):
        # Remove a common positive monomial factor before high-degree formulas.
        common = tuple(map(min, zip(*(m for c in coeff for m in c))))
        coeff = tuple(S.from_dict({tuple(a-b for a,b in zip(m,common)): v for m,v in c.items()})
                      for c in coeff)
        for i, c in enumerate(coeff):
            put(axis, f"coefficient_{i}", (-1)**(5-i)*c, True)
        for i,c in enumerate(newton_polynomials(coeff), 1):
            put(axis, f"newton_{i}", c)
        d1 = derivative(coeff)
        d2 = derivative(d1)
        put(axis, "cubic_discriminant", discriminant(d2))
        for i,c in enumerate(quartic_tests(d1)):
            put(axis, f"quartic_derivative_{i}", c)
        put(axis, "quartic_derivative_discriminant", discriminant(d1))
        if level >= 2:
            put(axis, "quintic_discriminant", discriminant(coeff))
        if level >= 1:
            sums = scaled_power_sums(coeff, 10)
            for i,j in combinations(range(4),2):
                for weight in (0,1):
                    put(axis, f"hermite_{i}_{j}_{weight}",
                        sums[2*i+weight]*sums[2*j+weight]-sums[i+j+weight]**2)
            for weight in (0,1):
                a,b,c,d,e = sums[weight:weight+5]
                put(axis, f"hermite_012_{weight}", a*c*e+2*b*c*d-a*d*d-b*b*e-c**3)
            minors = projected_minors(columns, PROJECTIONS[axis])
            lead = coeff[-1]
            for j in (1,2,3):
                degree = max((i+k for i,a in enumerate(minors[0]) for k,b in enumerate(minors[j]) if a and b), default=0)
                a = sum((u*v*lead**(degree-i-k)*sums[i+k]
                         for i,u in enumerate(minors[0]) for k,v in enumerate(minors[j]) if u and v), S.zero)
                put(axis, f"minor_trace_{j}", a)
    return tests


def exact_combination(tests, certificate):
    pol = S.zero
    strict = False
    for name, shift, ratio in certificate:
        weight = sp.Rational(ratio)
        assert weight > 0 and all(i >= 0 for i in shift)
        expression, is_strict = tests[name]
        pol = pol.set_ring(S.clone(domain=sp.QQ)) if pol.ring.domain != sp.QQ else pol
        R = pol.ring
        pol += R.from_dict({tuple(a+b for a,b in zip(m,shift)): v*weight for m,v in expression.items()})
        strict |= is_strict
    return automatically_negative(pol, strict)


@cache
def shift_set(degree):
    return tuple(x for x in product(range(degree+1), repeat=3) if sum(x)<=degree)


def propose_lp(tests, degree):
    coordinates = {}
    rows, cols, entries, columns, strict = [], [], [], [], []
    for name, (poly, is_strict) in tests.items():
        for shift in shift_set(degree):
            j = len(columns)
            columns.append((name,shift))
            strict.append(is_strict)
            for mono,value in poly.items():
                row = tuple(a+b for a,b in zip(mono,shift))
                rows.append(coordinates.setdefault(row,len(coordinates)))
                cols.append(j)
                entries.append(value)
    if not columns:
        return None
    matrix = csc_matrix((np.array(entries,dtype=float),(rows,cols)),shape=(len(coordinates),len(columns)))
    # Two LPs allow either a strict constraint or a strictly negative monomial.
    # Column scaling also controls the high-degree discriminant coefficients.
    scales = np.maximum(1,np.asarray(abs(matrix).max(axis=0).toarray()).ravel())
    normalized = matrix @ diags(1/scales)
    row_sums = np.asarray(normalized.sum(axis=0)).ravel()
    for objective in (np.zeros(len(columns)), row_sums):
        equality = np.array([strict],dtype=float) if not objective.any() else np.ones((1,len(columns)))
        if not equality.any():
            continue
        result = linprog(objective,A_ub=normalized,b_ub=np.zeros(normalized.shape[0]),
                         A_eq=equality,b_eq=[1],method="highs")
        if not result.success:
            continue
        # Recover a modest ratio relative to the largest weight rather than
        # rationalizing the arbitrary LP normalization directly.
        vals = result.x/scales
        vals /= vals.max()
        for bound in (10**4,10**7,10**10):
            rational = [Fraction(float(v)).limit_denominator(bound) for v in vals]
            cert = [[name,shift,str(k)] for (name,shift),k in zip(columns,rational) if k>0]
            if exact_combination(tests,cert):
                return cert
    return None


def bernstein_array(poly, compactify):
    """Tensor Bernstein coefficients, scaled by one positive integer."""
    degrees = tuple(max(e[j] for e in poly) for j in range(3))
    scales = []
    for d in degrees:
        coefficients = [comb(d,i) for i in range(d+1)]
        common = lcm(*coefficients)
        scales.append([common//c for c in coefficients])
    data = np.zeros(tuple(d+1 for d in degrees), dtype=object)
    for m, value in poly.items():
        data[m] = int(value)*scales[0][m[0]]*scales[1][m[1]]*scales[2][m[2]]
    if not compactify:
        for axis,d in enumerate(degrees):
            transform = np.array([[comb(i,j) if j<=i else 0 for j in range(d+1)]
                                  for i in range(d+1)], dtype=object)
            data = np.moveaxis(np.tensordot(transform,data,axes=(1,axis)),0,axis)
    return data


def de_casteljau(data, axis):
    """Split at the midpoint, retaining exact integer numerators."""
    levels = np.moveaxis(data,axis,0)
    left, right = np.empty_like(levels), np.empty_like(levels)
    d = len(levels)-1
    left[0], right[d] = levels[0]*(1<<d), levels[-1]*(1<<d)
    for i in range(1,d+1):
        levels = levels[:-1]+levels[1:]
        left[i], right[d-i] = levels[0]*(1<<(d-i)), levels[-1]*(1<<(d-i))
    return np.moveaxis(left,0,axis),np.moveaxis(right,0,axis)


def bernstein_proof(tests, max_boxes, max_depth, *, compactify=True):
    """Exclude dyadic box interiors. Full-dimensional persistence covers seams."""
    tensors = {name:(bernstein_array(poly,compactify),strict) for name,(poly,strict) in tests.items()}
    stack = [("", tensors)]
    leaves = []
    visited = 0
    unresolved = None
    while stack:
        path, box = stack.pop()
        visited += 1
        split_candidates = {}
        for name,(data,strict) in box.items():
            hi = data.max()
            if hi <= 0 and (strict or data.min() < 0):
                leaves.append([path,name])
                break
            if hi > 0 and data.min() < 0:
                split_candidates[name] = (data,strict)
        else:
            if len(path)>=max_depth or visited>=max_boxes or not split_candidates:
                unresolved = path
                break
            axis = len(path)%3
            left, right = {}, {}
            for name,(data,strict) in split_candidates.items():
                a,b = de_casteljau(data,axis)
                left[name], right[name] = (a,strict),(b,strict)
            stack.extend(((path+"1",right),(path+"0",left)))
    if unresolved is None:
        return leaves, visited
    return None, (visited, unresolved)


def narrow_3452071(tests):
    """Substitute p=725abc²/1716, q=5c/12, r=25bc²/143."""
    scales = (sp.Rational(725,1716), sp.Rational(5,12), sp.Rational(25,143))
    transformed = {}
    for name,(poly,strict) in tests.items():
        values = {(i,i+k,2*i+j+2*k): value*scales[0]**i*scales[1]**j*scales[2]**k
                  for (i,j,k),value in poly.items()}
        denominator = lcm(*(int(v.q) for v in values.values()))
        transformed[name] = trim(S.from_dict({m:int(c*denominator) for m,c in values.items()})),strict
    return transformed


def columns_for(network):
    return tuple(COLUMN[s][p] for s,p in enumerate(network))


def raw_eliminants(columns, rates):
    """Build all three eliminants independently with exact SymPy determinants."""
    results = []
    for indices in PROJECTIONS:
        vector = [sp.Matrix(columns[i])*rates[i] for i in indices]
        matrix = sp.Matrix.hstack(*(vector[i]+T*vector[j] for i,j in PAIRS[:3]), vector[3])
        D = [(-1)**i*matrix[:, [j for j in range(4) if i!=j]].det() for i in range(4)]
        results.append(sp.Poly(D[0]*D[3]-D[1]*D[2],T))
    return results


def expr_tests(columns):
    """Independent direct expansion of the saved certificate's inequalities."""
    u,v,w = sp.symbols("p q r",positive=True)
    variables = (u,v,w)
    polynomials = raw_eliminants(columns,(1,1,1,u,1,v,w))
    results = {}
    for axis, polynomial in enumerate(polynomials):
        assert polynomial.degree()==5
        lead = sp.Poly(polynomial.LC(),*variables,domain=sp.QQ)
        assert len(lead.terms())==1
        orientation = sp.sign(lead.LC())
        coeff = [sp.Poly(polynomial.nth(i)*orientation,*variables,domain=sp.QQ) for i in range(6)]

        def trim_exact(poly):
            terms = poly.terms()
            factors = tuple(map(min,zip(*(m for m,_ in terms))))
            divisor = gcd(*(int(value) for _,value in terms))
            return sp.Poly.from_dict(
                {tuple(i-j for i,j in zip(m,factors)): value/divisor for m,value in terms},
                variables,domain=sp.QQ
            ).as_expr()

        for i,c in enumerate(coeff):
            results[f"{axis}:coefficient_{i}"] = trim_exact((-1)**(5-i)*c), True
        for i in range(1,5):
            condition = comb(5,i-1)*comb(5,i+1)*coeff[i]**2 - comb(5,i)**2*coeff[i-1]*coeff[i+1]
            results[f"{axis}:newton_{i}"] = trim_exact(condition), False
    return variables, results


def guard_identity(left,right,variables):
    assert sp.Poly(left-right,*variables,domain=sp.QQ).is_zero


def newton_1205603(variables, tests):
    """Check the identities for the coefficient guards and direct contradiction."""
    p,q,r = variables
    A = 2-p
    B = p-2*q-2*r
    C = p*(q-1)+q-r
    for key, value in (("0:coefficient_1",A), ("2:coefficient_4",B), ("1:coefficient_1",C)):
        guard_identity(tests[key][0],value,variables)
    # These identities show, in order, 1-q>0, 2q-1>0, p-1>0 and 3-p>0.
    guard_identity(2*(1-q), A+B+2*r, variables)
    guard_identity(q*(2*q-1), C+(B+2*r)*(1-q)+r, variables)
    guard_identity(p-1, B+2*q-1+2*r, variables)
    guard_identity(3-p, 1+A, variables)
    # The leading coefficient is a fixed positive rational multiple after trim.
    target = 5*(B+2*r)*(B+q+r)+r*(3+2*(p-1)*(3-p))
    poly = sp.Poly(-tests["0:newton_1"][0],*variables,domain=sp.QQ)
    factor = sp.Poly(target,*variables,domain=sp.QQ)
    ratio = poly.LC()/factor.LC()
    assert ratio>0
    guard_identity(poly.as_expr(),ratio*target,variables)


def guards_3452071(variables,tests):
    p,q,r = variables
    A = 4*q-p
    B = p*(r+1)-4*q-4*r+1
    C = 1+r*(1-q)-3*q-2*p
    D = p*(r-3)+2*(q-r)
    E = r*(q+2)-p
    F = p*(q-r)+(q-r)**2-2*r
    for key, value in (("0:coefficient_4",A), ("2:coefficient_1",B), ("1:coefficient_1",C),
                       ("1:coefficient_4",D), ("2:coefficient_4",E), ("2:coefficient_2",F)):
        guard_identity(tests[key][0],value,variables)
    G = 1-4*r*(1-q)
    guard_identity(G,B+(r+1)*A,variables)
    H = 5-12*q
    guard_identity(H,4*C+G+8*p,variables)
    K = 3-7*r
    guard_identity(K,3*G+r*H,variables)
    guard_identity(2*(q-r),D+p*(K+6*r),variables)
    guard_identity(29*r-12*p,12*E+r*H,variables)
    intermediate = q*q-(2-q*(q+2))*r
    guard_identity(intermediate,F+E*q+p*r+r*(2*q-r),variables)
    guard_identity(144*q*q-143*r,144*intermediate+r*H*(29+12*q),variables)


def direct_box_test(poly, variables, path, strict):
    """Independent SymPy affine expansion followed by the power-to-Bernstein formula."""
    left = [sp.Rational(0)]*3
    right = [sp.Rational(1)]*3
    for i,bit in enumerate(path):
        axis = i%3
        middle = (left[axis]+right[axis])/2
        if bit=="0":
            right[axis] = middle
        else:
            left[axis] = middle
    axes = dict(zip(variables,[a+(b-a)*v for a,b,v in zip(left,right,variables)]))
    affine = sp.Poly(poly.as_expr().subs(axes,simultaneous=True),*variables,domain=sp.QQ)
    degrees = poly.degree_list()
    terms = affine.terms()
    coefficients = [
        sum(value*sp.prod(sp.Rational(comb(i,j),comb(n,j)) for i,j,n in zip(index,m,degrees))
            for m,value in terms if all(i>=j for i,j in zip(index,m)))
        for index in product(*(range(n+1) for n in degrees))
    ]
    return max(coefficients)<=0 and (strict or min(coefficients)<0)


def verify_box_tree(certificate):
    paths = {path for path,_ in certificate}
    assert len(paths)==len(certificate)
    assert all(set(path)<={"0","1"} for path in paths)
    assert all(not any(path[:i] in paths for i in range(len(path))) for path in paths)
    assert sum(sp.Rational(1,2**len(path)) for path in paths)==1


def check_bernstein_3452071(variables, tests, certificate):
    guards_3452071(variables,tests)
    verify_box_tree(certificate)
    a,b,c = sp.symbols("a b c")
    rates = sp.Rational(725,1716)*a*b*c*c, sp.Rational(5,12)*c, sp.Rational(25,143)*b*c*c
    for path,key in certificate:
        expr,strict = tests[key]
        transformed = sp.Poly(expr.subs(dict(zip(variables,rates)),simultaneous=True),a,b,c,domain=sp.QQ)
        power = tuple(map(min,zip(*transformed.monoms())))
        divisor = sp.Poly(sp.prod(v**i for v,i in zip((a,b,c),power)),a,b,c,domain=sp.QQ)
        reduced = transformed.exquo(divisor)
        assert direct_box_test(reduced,(a,b,c),path,strict), (path,key)


def replay(result):
    """Reconstruct and check all exact identities from the reaction vectors."""
    expected_orbits = {"".join(map(str,n)) for n,_ in residual_orbits()}
    if set(result["orbits"]) != expected_orbits:
        raise ValueError(f"Orbit mismatch: expected {len(expected_orbits)}, got {len(result['orbits'])}")
    counts = Counter()
    for network,universe in residual_orbits():
        name = "".join(map(str,network))
        entry = result["orbits"][name]
        if universe != entry["universe"]:
            raise ValueError(f"Universe mismatch for {name}: {universe} != {entry['universe']}")
        columns = columns_for(network)
        variables,tests = expr_tests(columns)
        proof = entry["certificate"]
        if proof is None:
            raise ValueError(f"Unclosed residual orbit without certificate: {name} (U{universe})")
        tier = proof["tier"]
        if tier=="monomial_lp":
            missing = {key for key,_,_ in proof["data"]}-tests.keys()
            if missing:
                # The exact determinant replay above verifies the underlying
                # quintics independently even for optional higher-order tests.
                replay_polys = inequalities(columns,proof["level"])
                for key in missing:
                    poly,is_strict = replay_polys[key]
                    tests[key] = sum(value*sp.prod(x**i for x,i in zip(variables,m))
                                     for m,value in poly.items()),is_strict
            expression = 0
            strict = False
            for key,shift,value in proof["data"]:
                weight = sp.Rational(value)
                assert weight>0 and len(shift)==3 and min(shift)>=0
                term,is_strict = tests[key]
                expression += weight*term*sp.prod(x**i for x,i in zip(variables,shift))
                strict |= is_strict
            coefficient = sp.Poly(expression,*variables,domain=sp.QQ).coeffs()
            assert max(coefficient,default=0)<=0 and (strict or min(coefficient,default=0)<0), name
        elif tier=="derived_newton":
            assert name=="1205603"
            newton_1205603(variables,tests)
        elif tier=="bernstein":
            assert name=="3452071"
            check_bernstein_3452071(variables,tests,proof["data"])
        else:
            raise ValueError((name,tier))
        # Replay four-root shape controls on the projective positive kernel.
        for axis,points in enumerate(result["kernel_controls"][name]):
            for i,rates in enumerate(points):
                assert min(rates)>0 and all(sum(c[j]*k for c,k in zip(columns,rates))==0 for j in range(3))
                E = raw_eliminants(columns,rates)[axis]
                Q = E.exquo(sp.Poly(T-1,T))
                a,b,c,d,e = Q.all_coeffs()
                if i<2:
                    value = quartic_tests((e,d,c,b,a))[i]
                else:
                    value = Q.discriminant()
                assert value>0,(name,axis,i)
        counts[f"{universe}:{tier}"] += 1
    if sum(counts.values()) != len(expected_orbits):
        raise ValueError(f"Closed orbit count mismatch: {sum(counts.values())} != {len(expected_orbits)}")
    return dict(sorted(counts.items()))


RESTRICTED_WITNESS = [
    ("C","A",422), ("B","AC",179), ("B","AB",1027), ("BC","0",1920),
    ("A","0",628), ("AC","BC",2830), ("AB","BC",1), ("0","C",16),
]


def replay_upper_bound():
    sys.path.insert(0,str(PROJECT/"search/inverse"))
    from verify_witness import reaction_polynomials, verify_reactions

    reactions = [{"reactant":list(a.replace("0","")), "product":list(b.replace("0","")), "rate":str(k)}
                 for a,b,k in RESTRICTED_WITNESS]
    assert len(reactions)==8 and all(len(row["product"])<=2 for row in reactions)
    x,y,z = sp.symbols("x y z")
    f0,f1,f2 = (pol.as_expr() for pol in reaction_polynomials(reactions))
    den = sp.Poly(2716800*z*z-551805*z+28103,z)
    assert den.discriminant()<0 and den.LC()>0
    curve = {x:(7680*z+716)/den.as_expr(), y:11320*z/den.as_expr()}
    assert sp.cancel(f1.subs(curve)) == 0
    assert sp.cancel((f0+f2).subs(curve)) == 0
    # For positive z, f1 gives y as a multiple of x, and f0+f2 is then
    # linear in x with this nonzero coefficient. Thus the curve is exhaustive.
    y_of_x = 2830*x*z/(179+1920*z)
    assert sp.cancel(f1-(179+1920*z)*(y_of_x-y))==0
    assert sp.cancel((f0+f2).subs(y,y_of_x).diff(x) + 4*den.as_expr()/(179+1920*z))==0
    numerator,denominator = sp.cancel(f2.subs(curve)).as_numer_denom()
    polynomial = sp.Poly(numerator,z,domain=sp.QQ)
    assert sp.Poly(denominator,z,domain=sp.QQ).monic()==(den**2).monic()
    checkpoints = [0,sp.Rational(1,15),sp.Rational(21,250),sp.Rational(23,250),
                   sp.Rational(1,10),sp.Rational(11,100)]
    signs = [sp.sign(polynomial.eval(point)) for point in checkpoints]
    assert signs==[1,-1,1,-1,1,-1]
    assert polynomial.degree()==5 and polynomial.count_roots(0,sp.oo)==5
    derivative = sp.Matrix([f0,f1,f2]).jacobian((x,y,z)).det()
    jac_num = sp.Poly(sp.cancel(derivative.subs(curve)).as_numer_denom()[0],z,domain=sp.QQ)
    assert polynomial.gcd(jac_num).degree()==0
    result = verify_reactions(reactions)
    assert result["num_positive"]==result["num_positive_nondegenerate"]==5
    assert result["num_stable"]==3
    result["independent_curve_replay"] = {
        "denominator":str(den.as_expr()),"quintic":str(polynomial.as_expr()),
        "checkpoints":list(map(str,checkpoints)), "signs":[int(sign) for sign in signs],
        "sturm_positive_count":5,"jacobian_gcd_degree":0,
    }
    return result


def run(args):
    output = {}
    cases = residual_orbits()
    previous = {}
    if args.resume and OUTPUT.exists():
        data = json.loads(OUTPUT.read_text())
        previous = data.get("orbits",data)
    for j,(network, universe) in enumerate(cases):
        name = "".join(map(str,network))
        if name in previous and previous[name]["certificate"]:
            output[name] = previous[name]
            continue
        columns = columns_for(network)
        certificate = check_kernel_tier(columns)
        assert certificate is None, (name,certificate)
        proof = None
        if name=="1205603":
            proof = {"tier":"derived_newton", "data":"positive coefficient guards in replay"}
        elif name=="3452071":
            tests = narrow_3452071(inequalities(columns,0))
            cert, visited = bernstein_proof(tests,max(args.boxes,8),args.depth,compactify=False)
            assert cert is not None, visited
            proof = {"tier":"bernstein", "level":0, "data":cert}
        else:
            for level in range(args.level+1):
                tests = inequalities(columns,level)
                for key,(poly,strict) in tests.items():
                    if automatically_negative(poly,strict):
                        proof = {"tier":"invariant_sign", "level":level, "data":key}
                        break
                if proof is None:
                    for degree in range(args.shifts+1):
                        if cert := propose_lp(tests,degree):
                            proof = {"tier":"monomial_lp", "level":level, "shifts":degree, "data":cert}
                            break
                if proof is not None:
                    break
        output[name] = {"universe":universe, "certificate":proof}
        print(j+1,name,universe,proof and {k:v for k,v in proof.items() if k!="data"},flush=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--level",type=int,choices=(0,1,2),default=0)
    parser.add_argument("--shifts",type=int,default=2)
    parser.add_argument("--boxes",type=int,default=0)
    parser.add_argument("--depth",type=int,default=36)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--replay",action="store_true",help="check saved certificates without running LP")
    parser.add_argument("--no-report",action="store_true",help="skip writing replay reports and the manifest")
    args = parser.parse_args()
    if args.no_report and not args.replay:
        parser.error("--no-report requires --replay")
    if args.replay:
        data = json.loads(OUTPUT.read_text())
        counts = replay(data)
    else:
        data = {
            "source_order": ["0","A","B","AB","C","AC","BC"],
            "axis_order": ["A","B","C"],
            "orbits":run(args),
            "kernel_controls":kernel_high_order_controls(residual_orbits()),
            "restricted_witness":RESTRICTED_WITNESS,
        }
        counts = replay(data)
        data["counts"] = counts
        temporary = OUTPUT.with_suffix(".json.tmp")
        temporary.write_text(json.dumps(data,indent=2)+"\n")
        temporary.replace(OUTPUT)
    assert data["restricted_witness"]==[list(row) for row in RESTRICTED_WITNESS] or not args.replay
    witness = replay_upper_bound()
    print(counts)
    if args.no_report:
        return
    RUN.mkdir(parents=True,exist_ok=True)
    (RUN/"restricted_witness_replay.json").write_text(json.dumps(witness,indent=2)+"\n")
    write_manifest(RUN,project=PROJECT.name,track="seven-reaction closure",
                   command=shlex.join(["python3","-B",*sys.argv]),
                   seed=41022,summary={"counts":counts,"upper_bound_positive":5,"upper_bound_stable":3})


if __name__ == "__main__":
    main()
