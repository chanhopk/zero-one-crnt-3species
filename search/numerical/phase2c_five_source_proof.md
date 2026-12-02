# Sharp five-source bound for quadratic zero-one networks

**[T2: Exact Symbolic]** A full-dimensional three-species quadratic zero-one
network with exactly five distinct sources has at most two positive
nondegenerate equilibria. This bound is attained with one reaction per source.

## Newton-polytope reduction

Each set of five sources consists of five points selected from
`0, A, B, C, AB, AC, BC`. For each support form the matrix with columns
`(1, exponent_A, exponent_B, exponent_C)`. Its five signed maximal minors
give an affine dependence if the support spans dimension three. Subtract a
multiple of this dependence from any convex representation until one
coefficient associated with a positive minor is zero. The resulting
tetrahedra cover the hull. Their interiors are disjoint because any two
representations differ by a multiple of the same dependence, and the
subtraction ends at the first zero. Each tetrahedron has normalized volume
equal to the absolute value of the corresponding minor.

The exact volume table has eighteen supports with normalized volume two and
three with volume three. By monotonicity of mixed volume, the common-support
BKK count bounds the number of positive nondegenerate equilibria even when
some coefficients vanish. The only volume-three supports are species
permutations of `0, A, AB, AC, BC`. The argument below handles that support.

## Volumes of three and the positive flux cone

Group the coefficients of the mass-action ODE by source to form a
three-by-five matrix `N`. In each entry the sign is nonpositive if the source
contains the species and nonnegative if it does not. Every matrix with these
signs is a zero-one ODE on this support. Each entry is realized independently
by adding or removing one species from its source.

Suppose there are three positive nondegenerate equilibria. The implicit
function theorem preserves these equilibria in disjoint positive
neighborhoods under small changes of the coefficients. We may therefore
perturb the matrix so its signs are strict and every three-column minor is
nonzero. The strict sign region is open, and each minor is a nonzero
polynomial in independently adjustable coefficients. The union of their zero
sets has empty interior.

The cone `ker(N) ∩ ℝ⁵₊` has dimension two. A positive steady state implies it
contains a strictly positive vector. The cone is pointed and has two
nonnegative extreme rays `L` and `R`. Each has at least one zero coordinate.
The projections onto any two coordinates are independent on `ker(N)`,
since the complementary three columns are invertible. Consequently each
ray has exactly one zero coordinate, they have no common zero, and the five
ratios `sᵢ = Lᵢ/Rᵢ`, allowing infinity, are distinct. The smallest ratio
is zero and the largest is infinity.

The positive projective fluxes are represented by `L+tR` with `t>0`.
The affine circuit in source order is `c = (−1, 2, −1, −1, 1)`. A vector
`L+tR` lifts to monomials at a positive steady state after common rescaling
if and only if

```text
H(t) = ∏ᵢ (Lᵢ+tRᵢ)^cᵢ = 1.
```

Indeed, the logarithms must lie in the span of the constant vector and the
three exponent columns. That span is the kernel of the affine circuit.
Its four independent columns give a unique concentration and rescaling.

## Derivative sign bound

For each species, the positive and negative groups of columns of `N`
must give the same weighted sum of the paired coordinates `(Lᵢ,Rᵢ)`.
The ratio of that sum lies strictly between the smallest and largest ratio
in each group. In source order `0, A, AB, AC, BC`, the positive groups are
`{0,BC}`, `{0,A,AC}`, and `{0,A,AB}`. The negative groups are their
respective complements.

Exactly 48 of the 120 ratio orders meet all three interval-overlap
conditions. For each, write the ordered finite ratios as
`0, d₁, d₁+d₂, d₁+d₂+d₃` with all gaps positive. Multiplying the logarithmic
derivative

```text
H′(t)/H(t) = ∑ᵢ: sᵢ<∞ cᵢ/(t+sᵢ)
```

by the product of its four denominators gives an integer-coefficient
polynomial in `t,d₁,d₂,d₃`. In 36 orders the coefficients in `t`
have no sign changes. In the other 12 orders they have at most one.
`phase2c_strict_five.py` verifies the coefficient signs by exact expansion
in the positive gaps and records all 48 cases. The leading coefficient is
`−cᵢ` for the infinite-ratio source, so the polynomial is nonzero.
Descartes’ rule gives at most one positive critical point of `H`.
Rolle’s theorem precludes three roots of `H=1`. This contradicts the
perturbed three-root system and proves the bound for the original
network, including boundary coefficients and tied ratios.

## An attaining integer-rate network

| Reaction | Rate |
|---|---:|
| `0 → B` | 1 |
| `A → AC` | 2 |
| `AB → 0` | 1 |
| `AC → AB` | 1 |
| `BC → A` | 1 |

The positive equations for A and C imply `z=x` and `y=2−x`. The B equation
then becomes `(x−1)(3x−1)=0`. Both roots lift to positive states,
`(1,1,1)` and `(1/3,5/3,1/3)`, with Jacobian determinants −2 and 10/9,
respectively. The [canonical witness](../../witnesses/witness_m5_sources5_roots2.json)
records both boxes and the unscaled ODE stability. Replay it from the
release root with `./reproduce.sh --witness witness_m5_sources5_roots2`.

Banaji and Feliu's Remark 5.8 concerns a broader class of quadratic
networks that also allows repeated species in a reactant.
[Banaji and Feliu, Remarks 5.7 and 5.8](https://link.springer.com/article/10.1007/s00285-026-02429-8)
