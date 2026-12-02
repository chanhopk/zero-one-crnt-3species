"""Independent exact funnel replay and targeted real-root search."""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, gcd, prod
import os
from pathlib import Path
import runpy
import shlex
import time

import numpy as np
import sympy as sp

from facet_filter import (
    COMPLEXES, LAB, PROJECT, PRODUCTS, RUN, canonical, positive_flux_feasible, screen,
)
import sys as _sys; from pathlib import Path as _Path
_sys.path.insert(0, str(next(p for p in _Path(__file__).resolve().parents if (p / 'utils' / 'manifest.py').exists())))
from utils.manifest import write_manifest

ALGEBRAIC = PROJECT / "search/algebraic"
CATALOG = Path(os.environ.get("M7_CATALOG_PATH", ALGEBRAIC / "m7_s7_survivors.json"))
CLOSURE = ALGEBRAIC / "m7_s7_close46_certs.json"
BIT_PERM = tuple(np.array([sum(((mask >> i) & 1) << p[i] for i in range(3))
                          for mask in range(8)]) for p in permutations(range(3)))
REORDER = np.array([0, 1, 2, 4, 3, 5, 6, 7])
V = np.array([[(i >> j) & 1 for j in range(3)] for i in range(8)])
BIT_NAMES = ("", "A", "B", "AB", "C", "AC", "BC", "ABC")
SOURCE_IDS = tuple(range(7))
VARY = (3, 5, 6)
RNG_SEED = 604624
WORDS = tuple(1 << (2*i) for i in SOURCE_IDS)
BINOM = tuple(comb(5, i) for i in range(6))
# Four columns in order 1,u,v,uv, with exponent of the projected variable.
GROUPS = tuple(tuple([(j, V[j, axis]) for j in SOURCE_IDS
                      if sum(V[j,b] << i for i,b in enumerate(k for k in range(3) if k!=axis)) == tag]
                     for tag in range(4)) for axis in range(3))


def bit_canonical(topologies):
    converted = REORDER[topologies[:, REORDER[:7]]]
    codes = np.stack([p[converted[:, np.argsort(p[:7])]] @ (8 ** np.arange(6, -1, -1))
                      for p in BIT_PERM])
    smallest = np.min(codes, axis=0)
    canonical_rows = (smallest[:, None] // 8 ** np.arange(6, -1, -1)) % 8
    return set(map(tuple, canonical_rows.tolist()))


def compare_catalog(records):
    candidates = np.load(RUN / "facet_survivors_mod_s3.npy")
    negative = np.load(RUN / "facet_flux_survivors_mod_s3.npy")
    all_a = bit_canonical(candidates)
    degree_b = {tuple(r[0]) for r in records if r[5] == 5}
    flux_a = bit_canonical(candidates[positive_flux_feasible(candidates)])
    neg_a = bit_canonical(negative)
    assert len(all_a) == 16584 and len(neg_a) == 14931
    assert neg_a <= degree_b == flux_a
    by_det = Counter()
    for network in all_a:
        vectors = columns(network)
        determinant = det(vectors[6], vectors[5], vectors[3])
        assert determinant != 0
        has_flux = network in flux_a
        assert (network in neg_a) == (determinant < 0 and has_flux)
        by_det["negative" if determinant < 0 else "positive", has_flux] += 1
    u42 = {network for network in all_a if 7 not in network}
    assert u42 == {network for network in neg_a if 7 not in network}
    assert len(u42) == 6432

    # Independently reproduce the complete pre-Puiseux cohort, including
    # orbits with BKK five whose fixed-ratio degree is smaller.
    counts = {k:[0, 0] for k in ("all", "rank3", "flux", "mixed", "mv5", "degree5")}
    mv_orbits = set()
    degree_orbits = set()
    det_triples = tuple(combinations(range(7),3))
    for start in range(0,7**7,16384):
        idx = np.arange(start,min(start+16384,7**7))
        choices = (idx[:,None] // (7 ** np.arange(6,-1,-1))) % 7
        tuples = PRODUCTS[np.arange(7),choices]
        tuples = tuples[canonical(tuples)]
        vars = COMPLEXES[tuples] - COMPLEXES[:7]
        in42 = np.all(tuples!=7,axis=1)
        rank3 = np.logical_or.reduce([
            np.sum(vars[:,i]*np.cross(vars[:,j],vars[:,k]),axis=1)!=0 for i,j,k in det_triples
        ])
        flux = rank3.copy()
        flux[rank3] = positive_flux_feasible(tuples[rank3])
        mixed = flux & (np.sum(vars[:, (6,5,4), (0,1,2)]>0,axis=1)>=2)
        mv = mixed.copy()
        tests = screen(tuples[mixed])
        mv[mixed] = tests["supports_mv5"]
        degree = mixed.copy()
        degree[mixed] = tests["mv5_fixed_ratio_generic_degree5"]
        for key, mask in zip(counts, (np.ones(len(tuples),bool),rank3,flux,mixed,mv,degree),strict=True):
            counts[key][0] += int(mask.sum())
            counts[key][1] += int((mask&in42).sum())
        mv_orbits.update(bit_canonical(tuples[mv]))
        degree_orbits.update(bit_canonical(tuples[degree]))
    assert mv_orbits == {tuple(r[0]) for r in records}
    assert degree_orbits == degree_b
    assert list(counts.values()) == [[137935,46800],[136767,46468],[85814,31970],
                                    [50364,17459],[26063,9948],[15798,6432]]
    return {
        "independent_counts_mod_s3_total_u42": counts,
        "face_survivors": len(all_a), "after_positive_flux": len(flux_a),
        "worker_degree5": len(degree_b), "negative_det_subset_intersection": len(neg_a & degree_b),
        "positive_det_in_worker_degree5": len(degree_b-neg_a),
        "removed_by_flux": len(all_a-flux_a), "puiseux_face_disagreements": len(flux_a^degree_b),
        "face_by_determinant_and_flux": {f"{sign}_flux_{flux}": count
                                         for (sign, flux), count in sorted(by_det.items())},
        "face_and_negative_flux_u42": len(u42),
        "full_catalog_mv5_symmetric_difference": len(mv_orbits ^ {tuple(r[0]) for r in records}),
    }


def columns(network):
    return V[list(network)] - V[:7]


def det(a, b, c):
    return int(a[0])*(int(b[1])*int(c[2])-int(b[2])*int(c[1])) + int(a[1])*(int(b[2])*int(c[0])-int(b[0])*int(c[2])) + int(a[2])*(int(b[0])*int(c[1])-int(b[1])*int(c[0]))


def polynomials(network):
    """Independent Segre polynomial construction with packed reaction-rate exponents."""
    v = columns(network).tolist()
    ds = {(i,j,k): det(v[i],v[j],v[k]) for i,j,k in permutations(SOURCE_IDS,3)}
    result = []
    for groups in GROUPS:
        minors = []
        for skip in range(4):
            terms = []
            for (i,a),(j,b),(k,c) in product(*(g for h,g in enumerate(groups) if h!=skip)):
                coefficient = (-1)**skip * ds[i,j,k]
                if coefficient:
                    terms.append((a+b+c,WORDS[i]+WORDS[j]+WORDS[k],coefficient))
            minors.append(terms)
        terms = [Counter() for _ in range(6)]
        for lhs,rhs,sign in ((0,3,1),(1,2,-1)):
            for a,ma,ca in minors[lhs]:
                for b,mb,cb in minors[rhs]:
                    terms[a+b][ma+mb] += sign*ca*cb
        result.append(tuple({k:v for k,v in c.items() if v} for c in terms))
    return result


def decode(word):
    return tuple((word >> (2*i)) & 3 for i in SOURCE_IDS)


def orient(projections):
    out = []
    for coeffs in projections:
        assert coeffs[0] and len(coeffs[5]) == 1
        leading = next(iter(coeffs[5].values()))
        out.append([{m: v*(1 if leading>0 else -1)*(-1)**(5-i) for m,v in c.items()}
                    for i,c in enumerate(coeffs)])
    return out


def flux_rays(network):
    """Independent circuit construction via exact rational nullspaces."""
    m = sp.Matrix(columns(network).T)
    rays = []
    for s in range(2,5):
        for indices in combinations(SOURCE_IDS,s):
            kernel = m[:,list(indices)].nullspace()
            if len(kernel) != 1 or min(kernel[0]) <= 0:
                continue
            k = kernel[0]*sp.ilcm(*(sp.denom(x) for x in kernel[0]))
            ray = [0]*7
            for i,v in zip(indices,k,strict=True):
                ray[i] = int(v)
            rays.append(ray)
    assert np.all(np.sum(rays,axis=0)>0)
    return rays


def multiply(lhs,rhs):
    out = Counter()
    for a,v in lhs.items():
        for b,w in rhs.items():
            out[tuple(x+y for x,y in zip(a,b,strict=True))] += v*w
    return out


def condense(poly):
    terms = {e:v for e,v in poly.items() if v}
    common = tuple(min(v) for v in zip(*terms))
    return {tuple(x-y for x,y in zip(e,common,strict=True)):v for e,v in terms.items()}


def normalized(ori):
    out = {}
    for axis,coeffs in enumerate(ori):
        polys = []
        for i,term in enumerate(coeffs):
            mono = Counter()
            for e,v in term.items():
                deg = decode(e)
                mono[tuple(deg[k] for k in VARY)] += v
            polys.append(mono)
            out[(axis,"coefficient",i)] = dict(mono)
        for j in range(1,5):
            a = multiply(polys[j],polys[j])
            b = multiply(polys[j-1],polys[j+1])
            out[(axis,"Newton",j)] = {
                e: BINOM[j-1]*BINOM[j+1]*a.get(e,0) - BINOM[j]**2*b.get(e,0)
                for e in a.keys() | b.keys()
            }
    return out


def audit_signs(records):
    tally = Counter()
    positive_det_tally = Counter()
    for row in records:
        network,_,universe,_,_,degree,_,kind,cert = row
        if degree != 5:
            continue
        ori = orient(polynomials(network))
        tally[kind or "unresolved"] += 1
        vectors = columns(network)
        if det(vectors[6], vectors[5], vectors[3]) > 0:
            positive_det_tally[kind or "unresolved"] += 1
        if kind == "coefficient_sign":
            assert any(max(c.values(),default=0)<=0 for c in ori[cert[0]])
        elif kind == "pair_certificate":
            lhs,rhs,shift,weight = cert
            weight = Fraction(weight)
            assert weight > 0
            a = {decode(e):v for e,v in ori[lhs[0]][lhs[1]].items()}
            b = {tuple(x+y for x,y in zip(decode(e),shift,strict=True)):weight*v
                 for e,v in ori[rhs[0]][rhs[1]].items()}
            assert all(a.get(e,0)+b.get(e,0)<=0 for e in a.keys() | b.keys())
        elif kind == "kernel_quartic":
            a,d = cert
            coeffs = ori[a]
            merged = Counter()
            for i in range(d+1,6):
                for e,v in coeffs[i].items():
                    merged[decode(e)] += (-1)**(i-d-1)*v
            if any(merged.values()):
                total = Counter()
                rays = flux_rays(network)
                forms = [{tuple(int(i==j) for i in range(len(rays))):ray[k]
                          for j,ray in enumerate(rays) if ray[k]} for k in SOURCE_IDS]
                for e,v in condense(merged).items():
                    term = {tuple(0 for _ in rays):v}
                    for k,n in enumerate(e):
                        for _ in range(n):
                            term = multiply(term,forms[k])
                    total.update(term)
                assert max(total.values(),default=0)<=0
        elif kind == "monomial_certificate":
            exact_inequalities = normalized(ori)
            total = Counter()
            strict = False
            for key,shift,w in cert:
                w = Fraction(w)
                assert w > 0 and min(shift) >= 0
                strict |= key[1]=="coefficient"
                for e,v in condense(exact_inequalities[tuple(key)]).items():
                    total[tuple(x+y for x,y in zip(e,shift,strict=True))] += w*v
            assert strict and max(total.values(),default=0)<=0
        else:
            assert kind is None
    assert tally == {"coefficient_sign":14877,"pair_certificate":726,"kernel_quartic":24,
                     "monomial_certificate":125,"unresolved":46}
    assert positive_det_tally.total() == 867
    assert positive_det_tally["unresolved"] == 0
    return dict(tally), dict(positive_det_tally)


def load_catalog():
    data = json.loads(CATALOG.read_text())
    return data["survivors"]


def audit(records):
    funnel = compare_catalog(records)
    exclusions, positive_det = audit_signs(records)
    data = {"funnel":funnel, "exclusions_replayed":exclusions,
            "positive_determinant_exclusions_replayed":positive_det}
    print(json.dumps(data),flush=True)
    (RUN / "funnel_audit.json").write_text(json.dumps(data,indent=2)+"\n")
    return data


def primitive(poly):
    reduced = condense(poly)
    content = gcd(*reduced.values())
    return {m: v // content for m, v in reduced.items()}


def box_sign(poly, path):
    """Exact Bernstein coefficients on a dyadic box via tensor binomial sums."""
    intervals = [(Fraction(0), Fraction(1))] * 3
    for depth, bit in enumerate(path):
        axis = depth % 3
        lo, hi = intervals[axis]
        mid = (lo + hi) / 2
        intervals[axis] = (lo, mid) if bit == "0" else (mid, hi)
    degrees = tuple(map(max, zip(*poly)))
    transforms = []
    for d, (lo, hi) in zip(degrees, intervals, strict=True):
        transforms.append([
            [sum(Fraction(comb(e, j) * comb(k, j), comb(d, j))
                 * lo**(e-j) * (hi-lo)**j for j in range(min(e, k)+1))
             for e in range(d+1)] for k in range(d+1)
        ])
    values = [sum(v * prod(transforms[a][k[a]][m[a]] for a in range(3))
                  for m, v in poly.items())
              for k in product(*(range(d+1) for d in degrees))]
    assert max(values) <= 0
    return {"degree": degrees, "min": str(min(values)), "max": str(max(values))}


def close_guard_replay(tests, orbit):
    p, q, r = sp.symbols("p q r")

    def expr(key):
        return sum(v*p**i*q**j*r**k for (i, j, k), v in tests[key].items())

    if orbit == "1205603":
        a, b, c = (expr(key) for key in ((0,"coefficient",1),(2,"coefficient",4),(1,"coefficient",1)))
        assert sp.expand(a-(2-p)) == sp.expand(b-(p-2*q-2*r)) == sp.expand(c-(p*(q-1)+q-r)) == 0
        assert sp.expand(a+b+2*r-2*(1-q)) == 0
        assert sp.expand(c+(b+2*r)*(1-q)+r-q*(2*q-1)) == 0
        assert sp.expand(b+2*q-1+2*r-(p-1)) == sp.expand(1+a-(3-p)) == 0
        contradiction = 5*(b+2*r)*(b+q+r)+r*(3+2*(p-1)*(3-p))
        newton = sp.Poly(-expr((0,"Newton",1)), p, q, r)
        target = sp.Poly(contradiction, p, q, r)
        assert newton.LC()/target.LC() > 0 and newton.monic() == target.monic()
        return

    assert orbit == "3452071"
    keys = ((0,"coefficient",4),(2,"coefficient",1),(1,"coefficient",1),
            (1,"coefficient",4),(2,"coefficient",4),(2,"coefficient",2))
    a, b, c, d, e, f = (expr(key) for key in keys)
    g, h, k = 1-4*r*(1-q), 5-12*q, 3-7*r
    inner = q*q-(2-q*(q+2))*r
    # Each identity has a positive right-hand side using the preceding guards.
    guards = ((g, b+(r+1)*a), (h, 4*c+g+8*p), (k,3*g+r*h),
              (2*(q-r),d+p*(k+6*r)), (29*r-12*p,12*e+r*h),
              (inner,f+e*q+p*r+r*(2*q-r)),
              (144*q*q-143*r,144*inner+r*h*(29+12*q)))
    assert all(sp.expand(lhs-rhs) == 0 for lhs,rhs in guards)


def audit_closure(records, path):
    raw = path.read_bytes()
    data = json.loads(raw)
    residual = {"".join(map(str,row[0])):row for row in records if row[5] == 5 and row[7] is None}
    assert set(residual) == set(data["orbits"])
    assert data["axis_order"] == ["A","B","C"]
    assert data["source_order"] == ["0","A","B","AB","C","AC","BC"]
    counts = Counter()
    boxes = {}
    for orbit, row in residual.items():
        entry = data["orbits"][orbit]
        assert entry["universe"] == row[2]
        proof = entry["certificate"]
        assert proof is not None, orbit
        tier = proof["tier"]
        polys = normalized(orient(polynomials(row[0])))
        tests = {key: primitive(poly) for key, poly in polys.items() if any(poly.values())}

        def decode_key(label):
            axis, name = label.split(":")
            kind, degree = name.split("_")
            assert kind in {"coefficient", "newton"}
            return int(axis), "Newton" if kind == "newton" else kind, int(degree)

        if tier == "monomial_lp":
            total = Counter()
            strict = False
            assert proof["level"] == 0
            for label, shift, weight in proof["data"]:
                key = decode_key(label)
                weight = Fraction(weight)
                assert weight > 0 and len(shift) == 3 and min(shift) >= 0
                strict |= key[1] == "coefficient"
                for m, value in tests[key].items():
                    total[tuple(a+b for a,b in zip(m,shift,strict=True))] += weight * value
            assert max(total.values(), default=0) <= 0 and (strict or min(total.values()) < 0), orbit
        elif tier == "derived_newton":
            assert orbit == "1205603"
            close_guard_replay(tests, orbit)
        elif tier == "bernstein":
            assert orbit == "3452071" and proof["level"] == 0
            close_guard_replay(tests, orbit)
            leaves = proof["data"]
            paths = {path for path, _ in leaves}
            assert len(paths) == len(leaves) and all(set(path) <= {"0","1"} for path in paths)
            assert all(not any(path[:i] in paths for i in range(len(path))) for path in paths)
            assert sum(Fraction(1, 2**len(path)) for path in paths) == 1
            scales = (Fraction(725,1716), Fraction(5,12), Fraction(25,143))
            for leaf, name in leaves:
                transformed = {(i,i+k,2*i+j+2*k): value * prod(s**u for s,u in zip(scales,(i,j,k),strict=True))
                               for (i,j,k), value in tests[decode_key(name)].items()}
                boxes[leaf] = {"test": name, **box_sign(condense(transformed), leaf)}
        else:
            raise ValueError((orbit, tier))
        counts[f"{row[2]}:{tier}"] += 1

    verifier = runpy.run_path(str(PROJECT/"search/inverse/verify_witness.py"))["verify_reactions"]
    witness = [{"reactant":list(a.replace("0", "")), "product":list(b.replace("0", "")), "rate":str(rate)}
               for a,b,rate in data["restricted_witness"]]
    assert len(witness) == 8 and all(len(r["product"]) <= 2 for r in witness)
    exact = verifier(witness)
    assert exact["num_positive"] == exact["num_positive_nondegenerate"] == 5
    assert exact["num_stable"] == 3
    (RUN/"close46_restricted_upper_replay.json").write_text(json.dumps(exact,indent=2)+"\n")
    summary = {"sha256":sha256(raw).hexdigest(),"counts":dict(counts),"bernstein_leaves":boxes,
               "upper_witness":{"reactions":8,"positive_nondegenerate":5,"stable":3}}
    assert summary["counts"] == data["counts"]
    print(json.dumps(summary), flush=True)
    (RUN/"close46_audit.json").write_text(json.dumps(summary,indent=2)+"\n")
    return summary


class Inequalities:
    """Evaluate normalized signs and unnormalized polynomial ratios in log rates."""

    def __init__(self, network):
        data = normalized(orient(polynomials(network)))
        self.keys = [(a,"coefficient",i) for a in range(3) for i in range(6)]
        self.keys += [(a,"Newton",i) for a in range(3) for i in range(1,5)]
        exponents = sorted({e for terms in data.values() for e,v in terms.items() if v})
        self.exponents = np.array(exponents)
        self.weights = np.array([[data[key].get(e,0) for e in exponents] for key in self.keys],float)
        self.abs_weights = abs(self.weights)
        self.exact = data

    def evaluate(self, points):
        log_mono = np.atleast_2d(points) @ self.exponents.T
        mono = np.exp(log_mono-log_mono.max(axis=1,keepdims=True))
        values = mono @ self.weights.T
        denominator = mono @ self.abs_weights.T
        return values, np.divide(values, denominator, out=np.zeros_like(values), where=denominator>0)

    def exact_strict(self, point, indexes):
        params = rational_parameters(point)
        return all(sum(v*params[0]**e[0]*params[1]**e[1]*params[2]**e[2]
                       for e,v in self.exact[self.keys[i]].items())>0 for i in indexes)


def rational_parameters(point):
    return [Fraction(f"{np.exp(v):.14g}") for v in point]


def rates_for(point):
    points = np.atleast_2d(point)
    rates = np.ones((len(points),7))
    rates[:, VARY] = np.exp(points)
    return rates


def exact_at(network, point, verifier):
    pars = rational_parameters(point)
    rates = [Fraction(1)]*7
    for k,r in zip(VARY,pars,strict=True):
        rates[k]=r
    reactions = [{"reactant":list(BIT_NAMES[i]),"product":list(BIT_NAMES[p]),"rate":str(rates[i])}
                 for i,p in enumerate(network)]
    data = verifier(reactions)
    return {"rates":list(map(str,rates)), "num_positive":data["num_positive_nondegenerate"],
            "stable":data["num_stable"], "exact_report":data}


def numerical_roots(coefficients, *, derivative=False):
    """Quintic or derivative roots, after rescaling the projected coordinate."""
    n = len(coefficients)
    signed = coefficients * np.array([1,-1,1,-1,1,-1])
    if derivative:
        signed = signed[:,1:] * np.arange(1,6)
    degree = signed.shape[1]-1
    mags = np.log(np.maximum(abs(signed),1e-295))
    scale = np.clip((mags[:,0]-mags[:,-1])/degree, -60, 60)
    transformed = (signed[:,:-1]/signed[:,-1:])*np.exp(
        scale[:,None]*(np.arange(degree)-degree)
    )
    companion = np.zeros((n,degree,degree))
    companion[:,np.arange(1,degree),np.arange(degree-1)] = 1
    companion[:,:,-1] = -transformed
    return np.linalg.eigvals(companion)*np.exp(scale[:,None])


def positive_projected(roots):
    return (roots.real>0)&(abs(roots.imag)<=2e-8*roots.real)


def recover(network, axis, points, coeffs):
    rates=rates_for(points)
    r = numerical_roots(coeffs)
    owner, j = np.nonzero(positive_projected(r))
    projected = r[owner,j].real
    if not len(owner):
        return [0]*len(points)
    c = rates[owner,:,None]*columns(network)[None,:,:]
    m = np.stack([sum(c[:,i]*(projected**v)[:,None] for i,v in g)
                  for g in GROUPS[axis]],axis=1)
    m /= np.maximum(abs(m).max(axis=1,keepdims=True),1e-295)
    minors = np.stack([(-1)**i*np.sum(m[:,a]*np.cross(m[:,b],m[:,d]),axis=1)
                       for i,(a,b,d) in enumerate(
                           tuple(tuple(j for j in range(4) if j!=i) for i in range(4)))],axis=1)
    with np.errstate(divide="ignore",invalid="ignore",over="ignore"):
        other = minors[:,1:3]/minors[:,0:1]
    keep = np.all(np.isfinite(other)&(other>0),axis=1)
    if not np.any(keep):
        return [0]*len(points)
    owner = owner[keep]
    exponent = V[:7].astype(float)
    free=tuple(i for i in range(3) if i!=axis)
    coords = np.zeros((len(owner),3))
    coords[:,free] = other[keep]
    coords[:,axis] = projected[keep]
    logs = np.log(coords)
    matrix = c[keep].transpose(0,2,1)

    def scaled_field(x):
        powers=x @ exponent.T
        terms=matrix*np.exp(powers-powers.max(axis=1,keepdims=True))[:,None,:]
        terms /= np.maximum(abs(terms).sum(axis=2,keepdims=True),1e-295)
        return terms.sum(axis=2),terms@exponent

    for _ in range(4):
        res,jac=scaled_field(logs)
        u,s,vh=np.linalg.svd(jac)
        inv=np.divide(1.,s,out=np.zeros_like(s),where=s>1e-13)
        step=np.sum(vh*((np.sum(u*res[:,:,None],axis=1)*inv)[:,:,None]),axis=1)
        valid_step=np.max(abs(step),axis=1)<1
        logs[valid_step]-=step[valid_step]
    res,jac=scaled_field(logs)
    singular=np.linalg.svd(jac,compute_uv=False)[:,-1]
    good=(np.max(abs(res),axis=1)<1e-10)&(singular>1e-10)
    unique=[[] for _ in points]
    for row, y in zip(owner[good],logs[good],strict=True):
        if all(np.max(abs(y-u))>1e-6 for u in unique[row]):
            unique[row].append(y)
    return [len(v) for v in unique]


def all_positive_projection_roots(values):
    return np.logical_and.reduce([
        np.all(positive_projected(numerical_roots(values[:,a*6:a*6+6])),axis=1) for a in range(3)
    ])


def pinned_draws(network,rng,samples):
    vertices=np.array(flux_rays(network),float)
    weights=10.**(-rng.uniform(0,9,(samples,len(vertices))))
    rates=weights@vertices
    return np.log(rates[:,VARY])+np.log(rates[:,:1])-np.log(rates[:,[1,1,2]])-np.log(rates[:,[2,4,4]])


def hunt_one(network, rng, verifier, budget):
    from scipy.optimize import differential_evolution, minimize

    poly = Inequalities(network)
    signs = list(range(18))
    masks = {"signs18":signs}
    masks.update({f"signs18_newton{a}":signs+list(range(18+4*i,22+4*i))
                  for i,a in enumerate("xyz")})
    masks["all30"] = list(range(30))
    results = {}
    evaluated = 0
    verified = {}
    rare = {}
    candidates = []
    masks = {label: np.asarray(indices) for label, indices in masks.items()}
    best_margins = {label: (-np.inf, None) for label in masks}

    def record_margins(points, margins):
        for label, indices in masks.items():
            scores = np.min(margins[:, indices], axis=1)
            i = scores.argmax()
            if scores[i] > best_margins[label][0]:
                best_margins[label] = (float(scores[i]), points[i].copy())

    def replay(point, reason):
        key = tuple(str(u) for u in rational_parameters(point))
        if key in verified:
            return
        item = exact_at(network, point, verifier)
        exact = item.pop("exact_report")
        item["roots"] = [{k: root[k] for k in ("t_interval", "det_j_interval", "det_j_sign")}
                         for root in exact["roots"]]
        item["trigger"] = reason
        verified[key] = item
        if item["num_positive"] >= 5:
            path = RUN / ("m7_five_roots_"+"".join(map(str,network))+".json")
            exact["products"] = list(network)
            path.write_text(json.dumps(exact,indent=2)+"\n")
            rare[str(path)] = item["num_positive"]
            print("CERTIFIED FIVE-ROOT WITNESS",network,item["rates"],flush=True)

    def watch(points, values):
        hit = all_positive_projection_roots(values)
        for point in points[hit]:
            distinct = True
            point_values = poly.evaluate(point)[0]
            for axis in range(3):
                roots = np.sort(numerical_roots(point_values[:,axis*6:axis*6+6]).real[0])
                distinct &= bool(np.all(np.diff(np.log(roots))>1e-7))
            if distinct:
                replay(point,"all three five-root positive projections")

    initial=np.vstack((pinned_draws(network,rng,1500),rng.uniform(-13,13,(1500,3)),
                       rng.uniform(-29,29,(800,3))))
    candidates.append(initial)
    for label,indices in masks.items():
        def objective(x):
            nonlocal evaluated
            points = np.atleast_2d(np.asarray(x).T)
            val,margins = poly.evaluate(points)
            evaluated += len(val)
            record_margins(points, margins)
            return -np.min(margins[:,indices],axis=1)
        # Multiple optimizers run on separate log boxes to explore both
        # moderate rates and thin strata at extreme parameter ratios.
        _, initial_margins = poly.evaluate(initial)
        warm = initial[np.min(initial_margins[:, indices], axis=1).argmax()]
        choices=[minimize(lambda x: objective(x)[0], np.clip(warm, -30, 30), method="Powell",
                          bounds=[(-30,30)]*3, options={"maxfev":220})]
        for halfwidth in ((12,31) if label in ("signs18","all30") else (28,)):
            choices.append(differential_evolution(
                objective,[(-halfwidth,halfwidth)]*3, maxiter=budget,popsize=12,
                updating="deferred",vectorized=True,polish=False,tol=1e-8,rng=rng,
            ))
        for item in choices:
            candidates.append(np.atleast_2d(item.x))
            if hasattr(item,"population"):
                candidates.append(item.population)

    for derivative in (True,False):
        for halfwidth in (13,30):
            def root_objective(x):
                nonlocal evaluated
                points=np.array(x).T
                values,margins=poly.evaluate(points)
                evaluated += len(values)
                record_margins(points, margins)
                cost=np.zeros(len(values))
                for axis in range(3):
                    a=axis*6
                    roots=numerical_roots(values[:,a:a+6],derivative=derivative)
                    cost += np.mean(abs(np.angle(roots))/np.pi,axis=1)
                # All three sets of projected roots must be positive at a five-root fiber.
                if not derivative and np.any(cost < 1e-6):
                    subset=cost<1e-6
                    watch(points[subset],values[subset])
                candidates.append(points[np.argsort(cost)[:2]].copy())
                return cost+np.maximum(0,-np.min(margins,axis=1))*.2
            differential_evolution(root_objective,[(-halfwidth,halfwidth)]*3,
                maxiter=budget,popsize=14,updating="deferred",vectorized=True,
                polish=False,tol=1e-9,rng=rng)

    bank=np.unique(np.concatenate(candidates),axis=0)
    values,margins=poly.evaluate(bank)
    record_margins(bank, margins)
    for label, (score, point) in best_margins.items():
        feasible = bool(score > 0 and poly.exact_strict(point,masks[label]))
        results[label] = {"best_margin":score,"exact_feasible_point":feasible,
                          "log_parameters":point.tolist(),
                          "rational_parameters":list(map(str,rational_parameters(point)))}
    watch(bank,values)
    num=np.maximum.reduce([recover(network,a,bank,values[:,a*6:a*6+6]) for a in range(3)])
    best = int(num.max())
    point_best=bank[num.argmax()]
    for point in bank[num>=4]:
        replay(point,"reconstructed four or more positive roots")
    if not any(v["num_positive"]==best for v in verified.values()):
        for ix in np.flatnonzero(num==best)[:8]:
            replay(bank[ix],"numerical root-count maximum")
            if any(v["num_positive"]==best for v in verified.values()):
                break
    return {
        "products":network,"universe":42 if 7 not in network else 49,
        "feasibility":results,"optimization_evaluations":evaluated,"root_bank_evaluations":len(bank),
        "numerical_max_positive":best, "best_root_log_parameters":point_best.tolist(),
        "exact_maximum_seen":max((v["num_positive"] for v in verified.values()),default=0),
        "exact_replays":list(verified.values()),"five_root_witness_files":rare,
    }


def hunt(records, *, budget, limit):
    rng=np.random.default_rng(RNG_SEED)
    verifier=runpy.run_path(str(PROJECT/"search/inverse/verify_witness.py"))["verify_reactions"]
    networks=[r[0] for r in records if r[5]==5 and r[7] is None]
    assert len(networks)==46
    out=[]
    started=time.perf_counter()
    for idx,network in enumerate(networks[:limit],1):
        row=hunt_one(network,rng,verifier,budget)
        out.append(row)
        print(json.dumps({"orbit":idx,"products":network,"feasible":{k:v["exact_feasible_point"]
            for k,v in row["feasibility"].items()},"margins":{k:v["best_margin"]
            for k,v in row["feasibility"].items()},"numeric":row["numerical_max_positive"],
            "exact":row["exact_maximum_seen"],"checks":len(row["exact_replays"])}),flush=True)
        (RUN/"hunt46.json").write_text(json.dumps({"rows":out,"seed":RNG_SEED,"budget":budget,
            "elapsed_seconds":time.perf_counter()-started},indent=2)+"\n")
    return {"orbits":len(out),"seed":RNG_SEED,"budget":budget,"elapsed_seconds":time.perf_counter()-started}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=("audit","hunt","both","close46"),default="both")
    parser.add_argument("--budget",type=int,default=105,help="DE generations per restart")
    parser.add_argument("--limit",type=int,default=46)
    parser.add_argument("--close46-file",type=Path,default=CLOSURE)
    args=parser.parse_args()
    records=load_catalog()
    RUN.mkdir(parents=True,exist_ok=True)
    results={}
    if args.stage in ("audit","both"):
        results["audit"]=audit(records)
    if args.stage in ("hunt","both"):
        results["hunt"]=hunt(records,budget=args.budget,limit=args.limit)
    if args.stage == "close46":
        results["close46"] = audit_closure(records,args.close46_file)
    write_manifest(RUN/f"funnel-and-hunt-{args.stage}",project=PROJECT.name,track="m7 theory",
                   command=shlex.join(["python3","-B",__file__,"--stage",args.stage,
                                       "--budget",str(args.budget),"--limit",str(args.limit),
                                       "--close46-file",str(args.close46_file)]),
                   seed=RNG_SEED,summary=results,repo_root=LAB)


if __name__=="__main__":
    main()
