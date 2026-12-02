# Sharp bound with one cross-bimolecular production term

For three-species quadratic zero-one kinetics, exactly one active cross-bimolecular production term permits **at most three nondegenerate positive steady states**. A system realizing all three exists in the 42-reaction universe. Thus the sharp maxima for 0, 1, 2, and 3 active terms are **3, 3, 5, and 5**, respectively, in both reaction universes.

## 1. Setting and positive degree

By relabeling the species, write

$$
f_i(x)=A_i+\sum_{j\ne i}P_{ij}x_j-x_i\left(D_i+\sum_{j\ne i}K_{ij}x_j\right)
+\mathbf 1_{i=3}\mu x_1x_2,
\qquad \mu>0,
$$

with all other coefficients nonnegative. First work with strictly positive coefficients and regular real zeros away from the coordinate planes. This suffices for an upper bound on nondegenerate positive zeros. Any selected finite set of such zeros persists under small perturbations by the implicit function theorem. Perturb the 18 ordinary coefficients to make them positive and the three constants slightly further to achieve regular data. In fact, with $f=A+g$, Sard's theorem excludes the critical values of $g$, and the images under $g$ of the coordinate planes also have measure zero. These changes stay within the one-mixed support. The perturbation argument concerns existence and nondegeneracy of the selected zeros. See the [degree conventions in the zero-mixed proof](zero_mixed_bound.md#1-reduction-to-strictly-positive-regular-data).

For $i=1,2$ take $R_i$ larger than $A_i/D_i$ and every $P_{ij}/K_{ij}$. Then $f_i<0$ whenever $x_i\ge R_i$ and the other coordinates are nonnegative. At a positive steady state the first two coordinates therefore lie below their bounds. Pick

$$
R_3>\frac{A_3+P_{31}R_1+P_{32}R_2+\mu R_1R_2}{D_3}.
$$

All positive zeros lie in the open box, and on each low face the corresponding $f_i$ is positive, while on each high face it is negative. A straight-line homotopy to the map $x\mapsto (R_1/2,R_2/2,R_3/2)-x$ preserves these signs. The box degree is $-1$. With regular zeros their local indices are $\pm1$, so their total count is odd.

## 2. An exterior real torus zero

Fix a coordinate $x_i=t\ge0$ and solve the other two equations at strictly negative coordinates. For example, at $x=(t,-v,-w)$ the equations $f_2=f_3=0$ become

$$
w=\frac{A_2+P_{21}t+(D_2+K_{21}t)v}{P_{23}+K_{23}v},\qquad
v=\frac{A_3+P_{31}t+(D_3+K_{31}t)w}{P_{32}+\mu t+K_{32}w}.
$$

For each fixed $t$ these are fractional-linear maps with all coefficients positive. Their composition has the form $v=(C+Ev)/(F+Hv)$ with positive $C,E,F,H$. The quadratic $Hv^2+(F-E)v-C$ has precisely one positive simple zero. Thus the negative pair exists uniquely and varies continuously in $t$. The first fraction is a weighted average of $(A_2+P_{21}t)/P_{23}$ and $(D_2+K_{21}t)/K_{23}$, so $w(t)$ grows at least linearly. For sufficiently large $t$, both $K_{1j}t-P_{1j}$ are positive, and $(K_{13}t-P_{13})w(t)$ dominates the term $-D_1t$ in $f_1(t,-v(t),-w(t))$. The same argument applies after exchanging species 1 and 2.

With $x_3=t$, the negative pair is defined by $f_1=f_2=0$. Neither pair equation contains a mixed production term. Both negative magnitudes grow at least linearly by the same weighted-average calculation. The missing component $f_3$ at this pair includes the additional nonnegative term $\mu vw$, and is again positive for large $t$.

On each coordinate face define the missing value as $f_i$ at $x_i=0$ and the unique negative pair just constructed. If any missing value is negative, the corresponding continuous branch meets $f_i=0$ at $t>0$. This gives a real torus zero with two negative coordinates. No missing value is zero for the regular data under consideration. It remains to treat the case of three positive missing values.

### All three missing values positive

Set $G(u)=f(-u)$ on the nonnegative orthant and put $G_i^\epsilon(u)=G_i(u)-\epsilon u_i^2$ for $\epsilon>0$. At a boundary point call an equilibrium of the present components saturated if every absent component satisfies $G_j^\epsilon\le0$. The following assertions hold for all sufficiently small $\epsilon$.

- The origin is unsaturated because the three inflows are positive. On axis $i$, the sole present equilibrium $r_i$ solves $A_i+D_i r_i-\epsilon r_i^2=0$. It tends to infinity as $\epsilon\downarrow0$. Every cross-bimolecular term vanishes on an axis. Each absent component on axis $i$ equals $A_j-P_{ji}r_i<0$, so all three axis equilibria are saturated.
- On a two-coordinate face, the present equations contain no mixed production. If species 3 is present, one of $u_1,u_2$ is zero. If species 3 is absent, its equation is a missing component. For any two present coordinates $u_i,u_j>0$ at a face equilibrium,
  $$
  (P_{ij}+K_{ij}u_i)u_j\le A_i+D_i u_i
  \quad\Longrightarrow\quad
  u_j\le \max(A_i/P_{ij},D_i/K_{ij}).
  $$
  This gives uniform bounds on the pair. As $\epsilon\downarrow0$, any limiting face equilibrium has both coordinates positive. A limit with one coordinate zero would leave the other present equation equal to a positive inflow plus a nonnegative self term. The limit must therefore be the unique negative pair of the unregularized equations, in the $u$ coordinates. Its missing value is strictly positive by hypothesis. Compactness then excludes saturated two-coordinate face equilibria for sufficiently small $\epsilon$.

Fix such an $\epsilon$. For $\delta>0$, consider $H_i(u)=u_iG_i^\epsilon(u)+\delta$. Choose $R_1,R_2$ greater than their axis equilibria and so large that $A_i+D_i R_i-\epsilon R_i^2<0$ for $i=1,2$. Then choose $R_3$ greater than its axis equilibrium with

$$
A_3+D_3 R_3-\epsilon R_3^2+\mu R_1R_2<0.
$$

For small $\delta$ the strict inward face signs give degree $-1$ for $H$ in the open box. Suppose $G^\epsilon$ has no positive zero. As $\delta\downarrow0$, a sequence of zeros of $H$ can limit only to a saturated boundary equilibrium. At a zero of $H$, every $u_i>0$ and $G_i^\epsilon(u)=-\delta/u_i<0$, so in the limit every absent component is nonpositive and every present one vanishes. The only eligible limits are the three axis equilibria. At axis $i$, the Jacobian of $u\mapsto(u_j G_j^\epsilon(u))_{j=1}^3$ is triangular after placing the present coordinate first. Its diagonal is $r_i(D_i-2\epsilon r_i)$ and the two absent component values, all strictly negative. Each axis point therefore gives exactly one nearby zero for small $\delta$ with local index $-1$. It lies in the open box because the two previously absent coordinates satisfy $u_j=-\delta/G_j^\epsilon(u)>0$. By compactness these three zeros exhaust the box for small $\delta$, giving degree $-3$. This contradicts degree $-1$ and proves that $G^\epsilon$ has a positive zero.

The positive zeros of $G^\epsilon$ are uniformly bounded as $\epsilon\downarrow0$. The first zero-mixed equation bounds $u_2,u_3$ by the displayed ratio bound, and the second bounds $u_1,u_3$. A subsequential limit gives a zero of $G$ with all coordinates strictly positive, since the regular data have no zero on a coordinate plane. Reflection gives an all-negative torus zero of $f$.

## 3. Upper bound and exact sharpness

A one-mixed Newton tuple contains the zero-mixed tuple and is contained in the full seven-monomial tuple. Both bounding tuples have normalized mixed volume five, so monotonicity gives five for the one-mixed tuple as well. Exact Minkowski-volume enumeration independently gives the same value. Li–Wang (1996), Theorem 1.1, bounds the number of isolated complex torus zeros, counted with multiplicity, by this mixed volume for arbitrary coefficients. The regular real zeros used here are simple and hence isolated in the complex torus. The bound applies even if there are other, positive-dimensional complex components. The exterior zero leaves at most four positive zeros. Their odd count reduces this to three. Persistence extends this upper bound on nondegenerate positive zeros to the entire one-mixed subclass, including specializations with degenerate equilibria or positive-dimensional loci. [Li–Wang (1996), Theorem 1.1](https://www.math.kth.se/math/GRU/2007.2008/SF2716/PAPERS/BKK.Li.pdf#page=1)

For sharpness, use the integer-coefficient field

$$
\begin{aligned}
f_1&=12+15y-2x-xy-47xz,\\
f_2&=12+15x-2y-xy-47yz,\\
f_3&=94+2xy-z(94+47x+47y).
\end{aligned}
$$

Here $f_1-f_2=(17+47z)(y-x)$. At a positive zero $x=y=t$ and $z=(1+t^2/47)/(1+t)$. The scalar residual $(1+t)f_1$ is $-2(t-1)(t-2)(t-3)$. These three simple positive roots lift uniquely. The difference direction has eigenvalue $-(17+47z)$, and the remaining Jacobian block is nonsingular by the scalar derivative and $\partial_z f_3<0$. The exact unscaled Jacobian check gives two stable equilibria. The 42-cone condition holds at equality, $2=1+1$ on the $xy$ block. The explicit lift uses $A+B\to A+C$ and $A+B\to B+C$, each at rate 1, for that block. The saved witness gives all reactions and exact isolated states. [One-mixed witness](../../witnesses/witness_one_mixed_m11_roots3.json)

The unrestricted-sign control has supports contained in the same one-mixed templates, with an active $xy$ term in the third equation. Its five simple positive roots follow from the factored pair differences of the underlying symmetric equations and an invertible row change. Thus the allowed support templates alone permit five.

Both cleared equations have generic bidegree $(2,2)$. Each projection resultant has generic degree 6, with one factor from the common affine base point $N_1=D_1=0$. Removing that factor leaves degree 5. In the order $P_1,P_2,P_3,P_1+P_2,P_1+P_3,P_2+P_3,P_1+P_2+P_3$, the exact Euclidean volumes are $1/2,1/2,5/6,6,19/3,19/3,131/6$. Their inclusion-exclusion sum is 5.

## 4. Phase-transition table

| Active cross-bimolecular production terms | 49-reaction universe | 42-reaction universe | Sharpness examples |
|---:|---:|---:|---|
| 0 | 3 | 3 | [Zero-mixed example](zero_mixed_bound.md#3-upper-bound-and-sharpness) |
| 1 | 3 | 3 | [One-mixed witness](../../witnesses/witness_one_mixed_m11_roots3.json) |
| 2 | 5 | 5 | [Eight-reaction full witness](../../witnesses/witness_m8_sources7_roots5_tristable.json) and [Eight-reaction restricted witness](../../witnesses/witness_cone42_m8_roots5_tristable.json) |
| 3 | 5 | 5 | Add $BC\to AB$ at rate $1/1000$ to the [two-mixed $\mathcal U_{42}$ witness](../../witnesses/witness_cone42_m8_roots5_tristable.json) |

All symbolic volumes, elimination degrees, controls, and sharpness witnesses are replayed by `witnesses/replay_t2.py` (invoked by `./reproduce.sh`). To replay the one-mixed checks and the perturbation directly from the release root, run

```sh
python3 -B proofs/algebraic/one_mixed_verify.py
```
