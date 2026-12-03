# Six- and seven-reaction exclusion certificates

Run from the release repository root.

```sh
python3 -B search/m7_u42_four/m6_s6_exclude.py --replay
python3 -B search/algebraic/m7_s7_close46.py --replay
./reproduce.sh --full-m7
```

The first two commands check the saved certificates over exact rationals
([T2: Exact Symbolic]). The full command regenerates the seven-reaction
catalog, cross-checks the enumeration with the independent Bernstein
face-rank filter, and replays the closure against the regenerated catalog.
The regenerated catalog and intermediate outputs are written to a temporary
directory.

## Shared encoding

Use species masks `A=1`, `B=2`, and `C=4`, with bitwise union for
complexes (so `AB=3` and `ABC=7`). Each orbit lists product masks in
increasing source-mask order. The axes `0`, `1`, and `2` correspond to
$x$, $y$, and $z$. At fixed projected coordinate $t$, write the steady-state
equations as $M(t)(1,u,v,uv)^\top=0$, with the other coordinates in axis
order. The columns are $1,u,v,uv$, the signed minors are
$D_i=(-1)^i\det M_{\widehat i}$ with zero-based column indices, and the
Segre eliminant is $E(t)=D_0D_3-D_1D_2$.

Positive coordinate and uniform field scalings normalize source rates.
For a positive diagonal coordinate map $S$ and positive scalar $\sigma$,
the normalized field is $g(v)=f(Sv)/\sigma$ and its Jacobian is
$J_g(v)=J_f(Sv)S/\sigma$. The scaling preserves positive equilibria,
Jacobian nonsingularity, and determinant sign. Eigenvalues and asymptotic
stability can change under this normalization.

## Six reactions (§5.4)

[`m6_s6_exclude.py`](search/m7_u42_four/m6_s6_exclude.py) enumerates supports
by the omitted source (representatives `0`, `A`, and `AB`) and
reconstructs the eliminants. Normalize four rates to $1$, leaving $p,q$
on `AC` and `BC`. Strip the maximal common power of $t$ from each nonzero
eliminant. For a quartic with four
positive roots counted with multiplicity, orient its leading coefficient
positively and write $E(t)=\sum_{i=0}^4(-1)^ic_it^i$. The
`axis:coefficient:i` tests are the strict $c_i>0$ for $i=0,1,2,3$.
The `axis:newton:i` tests are the weak inequalities
$\binom{4}{i-1}\binom{4}{i+1}c_i^2-\binom{4}{i}^2c_{i-1}c_{i+1}\ge0$
for $i=1,2,3$. Divide each test polynomial by its largest common $p,q$
monomial.

A [certificate](search/m7_u42_four/m6_s6_certs.json) summand
`[key,[i,j],positive_rational_string]` multiplies the reconstructed test
by $p^iq^j$ and the positive rational weight. The sum contradicts the
necessary signs when every coefficient is nonpositive and either some
coefficient is negative or some summand is strict. The replay enumerates
**137,935 orbits** and verifies **151 certificates** in $\mathcal U_{49}$,
including **54,660 orbits** and **43 certificates** in $\mathcal U_{42}$.

## Seven reactions (§5.3)

At a putative five-root rate vector, every nonzero specialized projection
must have strict alternating coefficients when oriented with a positive
leading coefficient. The initial sign screen in
[`m7_s7_enumerate.py`](search/algebraic/m7_s7_enumerate.py) tries both
orientations for each symbolically nonzero projection in the original
seven rates. In either orientation, every required positive coefficient
must contain at least one positive monomial coefficient.

For combined certificates, use an axis only if all nonzero monomial
coefficients of its symbolic leading coefficient have one sign. This fixes
the orientation throughout the positive rate domain.
[`m7_s7_close46.py`](search/algebraic/m7_s7_close46.py) reconstructs the
quintics with rates $(1,1,1,p,1,q,r)$ in source order and uses the fixed
orientation for the strict coefficient tests and weak quintic Newton
inequalities. It divides each test by its largest common $p,q,r$ monomial
and positive integer content to recover the primitive test. A
[certificate](search/algebraic/m7_s7_close46_certs.json) summand
`[key,[i,j,k],positive_rational_string]` multiplies the test by $p^iq^jr^k$
and the positive rational weight. The same coefficientwise contradiction
closes 44 of the 46 residual orbits. The other two use the guard and
Bernstein arguments below.

### `7774721`

Write $\chi_3(E)$ for the oriented cubic coefficient in the manuscript.
The saved primitive tests $T_x,T_y,T_z$ are `0:coefficient_3`,
`1:coefficient_3`, and `2:coefficient_3`. The undivided coefficients
satisfy $\chi_3(E_x)=2rT_x$, $\chi_3(E_y)=2qT_y$, and
$\chi_3(E_z)=2pT_z$. The certificate sums
$rT_x+qT_y+pT_z=-8pqr(2p+2q+2r+3)$, exactly half of the manuscript's
undivided sum $\chi_3(E_x)+\chi_3(E_y)+\chi_3(E_z)=-16pqr(2p+2q+2r+3)<0$.

### `1205603`

The strict coefficient guards `0:coefficient_1`, `2:coefficient_4`,
and `1:coefficient_1` are $A=2-p$, $B=p-2q-2r$, and
$C=p(q-1)+q-r$. Use $2(1-q)=A+B+2r$ and
$q(2q-1)=C+(B+2r)(1-q)+r$ to obtain $1/2<q<1$. Then
$p-1=B+2q-1+2r>0$ and $3-p=1+A>0$. The negation of `0:newton_1`
is a positive rational multiple of
$5(B+2r)(B+q+r)+r(3+2(p-1)(3-p))$. It is strictly positive under
the guards, contradicting the weak Newton inequality.

### `3452071`

The six coefficient guards checked in `guards_3452071` imply
$0<q<5/12$, $0<r<(144/143)q^2$, and $0<p<(29/12)r$. Write
$(p,q,r)=(725abc^2/1716,\,5c/12,\,25bc^2/143)$ with $(a,b,c)\in(0,1)^3$.
The raw `1:coefficient_3` and `0:newton_2` tests are divided by
$q$ and $50r^2$, respectively, to become primitive. Substitution into
the chart then exposes common monomial divisors $bc^3$ and $c^2$,
respectively.

The replay splits at midpoints in axis order $a,b,c$, with `0` selecting
the lower half and `1` the upper half. Exact tensor Bernstein
coefficients exclude prefixes `0`, `10`, and `110` using
`1:coefficient_3`, and prefix `111` using `0:newton_2`.
The prefixes are prefix-free and satisfy
$\sum_{\text{prefix}}2^{-|\text{prefix}|}=1$, so their boxes cover the
chart. Five nondegenerate positive equilibria would persist throughout an
open neighborhood of rates, including points off the splitting seams.
Exclusion on the box interiors therefore also rules out a witness on a seam.
