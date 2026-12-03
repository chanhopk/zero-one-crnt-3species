# Exact joint classification of positive equilibria and attractors

**Theorem.** For full-dimensional three-species quadratic zero-one mass-action systems, let $r$ count nondegenerate positive equilibria and let $s$ count all locally asymptotically stable positive equilibria. Both $\mathcal U_{49}$ and $\mathcal U_{42}$ have the following attainable pairs.

| $r$ | Attainable $s$ | Attainable $s$ when all positive equilibria are nondegenerate |
|---:|:---|:---|
| 0 | $0,1$ | $0$ |
| 1 | $0,1$ | $0,1$ |
| 2 | $1,2$ | $1$ |
| 3 | $1,2$ | $1,2$ |
| 4 | $2$ | $2$ |
| 5 | $3$ | $3$ |

The exclusion is proved below over all real positive rate vectors in $\mathcal U_{49}$. **[T2: Exact Symbolic]** The ten attainable pairs have explicit integer-rate witnesses in $\mathcal U_{42}$, with all positive roots accounted for by exact rational algebra. The $(0,1)$ and $(2,2)$ witnesses include complete cubic center-manifold certificates. The same stability classification gives $m_{\min,49}^{\rm stab}(s)=m_{\min,42}^{\rm stab}(s)=2s+2$ for $s=1,2,3$. [Witness archive](joint_rs_witnesses.json) · [Replay](verify_joint_rs.py)

## 1. Physical Jacobian and local degree

Every row has the form $f_i=N_i-x_iD_i$ with nonnegative coefficients. The monomials in $N_i$ and $D_i$ are square-free in the other species. When a positive equilibrium exists, any row with an absent sign group vanishes identically. An identically zero row makes its coordinate conserved and rules out both nondegenerate equilibria and attraction of an open neighborhood. This yields $(r,s)=(0,0)$ in that case, and also when no positive equilibria exist. Hence we may take all $N_i,D_i>0$ throughout the orthant. A non-isolated equilibrium cannot be locally asymptotically stable because every neighborhood contains a distinct stationary solution.

At a positive zero, let $d_i=D_i>0$ and $S=\operatorname{diag}(x_1,x_2,x_3)$. The similar matrix $S^{-1}J_fS$ has the form $\operatorname{diag}(d_i)(-I+R)$ with $r_{ii}=0$ and $|r_{ij}|\le1$. Each $r_{ij}$ is the difference of the fractions of the balanced production and consumption sums that involve $x_j$. Write $p_{ij}=r_{ij}r_{ji}$ and $T=r_{12}r_{23}r_{31}+r_{13}r_{32}r_{21}$. For the characteristic polynomial $\lambda^3+h_1\lambda^2+h_2\lambda+h_3$,
$$
\begin{aligned}
h_1 &= \sum_i d_i, & h_2 &= \sum_{i<j} d_i d_j(1-p_{ij}), \\
h_3 &= -\det J_f=d_1d_2d_3(1-\textstyle\sum_{i<j}p_{ij}-T),\\
h_1h_2-h_3 &= d_1d_2d_3(2+T)
  +\sum_{i<j}(d_i+d_j)d_id_j(1-p_{ij}).
\end{aligned}
$$
All principal minors of order two are nonnegative. If $h_3>0$, at least one of these minors is positive, since $p_{ij}=1$ for all three pairs would give $-2-T\le0$. The four strict cubic Routh–Hurwitz tests then hold, because $T\ge-2$. If $h_3<0$, the characteristic polynomial has a positive real root. Thus a nondegenerate equilibrium is locally asymptotically stable exactly when its determinant is negative. At a singular equilibrium with a strictly positive principal minor of order two, $h_2>0$, and the characteristic polynomial is $\lambda(\lambda^2+h_1\lambda+h_2)$. Zero is simple and both other eigenvalues have strictly negative real parts.

Every locally asymptotically stable equilibrium has local Brouwer degree $-1$ for $f$. Take a small closed ball $\overline V$ in the basin, centered at the equilibrium $p$. For any neighborhood of $p$, stability provides a smaller one whose forward orbits stay in the larger one. Continuous dependence and compactness give a uniform time for trajectories from $\overline V$ to enter the smaller neighborhood. Thus $\Phi_T(\overline V)\subset V$ for some $T>0$. For $0<t\le T$, $(\Phi_t-\mathrm{id})/t$ has no zero on the boundary, since a fixed point there contradicts convergence to $p$. The map extends uniformly at $t=0$ to $f$ on $\overline V$. Interpolating $\Phi_T$ to the constant $p$ inside the ball gives degree $\deg(p-\mathrm{id},V,0)=-1$. In particular, every sufficiently small perturbation has the same degree on that ball. If the perturbed zeros are regular, some zero in the ball has negative determinant.

The supports of all rows lie in $[0,1]^3\cap\{u_1+u_2+u_3\le2\}$, whose normalized volume is $3!(1-1/6)=5$. Mixed volume monotonicity and the isolated-root BKK bound give at most five isolated complex torus zeros counted with multiplicity, even if there are other components. A regular positive equilibrium consumes one unit. [Li–Wang, Theorem 1.1](https://math.unm.edu/~vageli/papers/FLEX/BKKroot.pdf#page=2)

## 2. Connected positive graphs and exceptional fibers

For the ordered variables $(x,y,z)$ write
$$
 f_1=A+Py-x(D+\alpha y),\quad
 f_2=C+Qx-y(E+\beta x),\quad
 f_3=c_0+c_1x+c_2y+c_3xy-z(c_4+c_5x+c_6y).
$$
Here $A,P,D,C,Q,E$ are affine in $z$ with nonnegative coefficients. The constants $\alpha,\beta,c_i$ are nonnegative. Put $D_1=D+\alpha y$ and substitute $x=(A+Py)/D_1$ throughout. The cleared second equation is
$$
 F_2=K_0+Hy-K_2y^2,\qquad
 K_0=CD+QA,\quad H=C\alpha+QP-ED-\beta A,\quad K_2=\alpha E+\beta P.
$$
Write $F_3=D_1 f_3((A+Py)/D_1,y,z)$. On $f_1=f_2=0$ the principal block $L=\partial(f_1,f_2)/\partial(x,y)$ has $\det L=-\partial_y F_2$. At a positive zero of the full system,
$$
 \det J_f=-\frac{\det\bigl(\partial(F_2,F_3)/\partial(y,z)\bigr)}{D_1}.
 \tag{1}
$$
These are Schur complement identities. Elimination preserves the positive equilibria and their nondegeneracy, and reverses the determinant sign relative to the cleared two-equation Jacobian via (1). The cleared equations carry no dynamical identification with the original vector field.

For $z>0$, each of $K_0,K_2$ is either positive everywhere or identically zero. If both are positive, there is one positive graph over $(0,\infty)$ with $\partial_yF_2=-\sqrt{H^2+4K_0K_2}<0$. For $K_0=0<K_2$ the graph is $y=H/K_2$ on $H>0$, and for $K_2=0<K_0$ it is $y=-K_0/H$ on $H<0$. Both have $\partial_yF_2<0$. If both vanish identically, $F_2=yH(z)$ and the projection consists of exceptional fibers, or all $z$ if $H\equiv0$.

Assume there is a positive equilibrium. Either some choice of eliminated pair is exceptional, or some choice gives a graph on a single interval. Here is the connectedness argument, including the sparse cases.

- For $K_0=0<K_2$, if $D\equiv0$ and $A\equiv0$, then $\alpha>0$, $x=P/\alpha$, and $f_2=0$ fixes one positive $y$ for each $z>0$. If $D\equiv0$ and $A\not\equiv0$, then $Q\equiv0$ and $H=C\alpha-\beta A$ is affine. If $D\not\equiv0$, then $C\equiv0$, so $Q>0$ by production in row two, and $A\equiv0$. The graph domain becomes $\{PQ-DE>0\}$. Disconnection requires two interior positive roots of this quadratic counted with multiplicity and positivity near $z=0$. Consequently $P(0),Q(0)>0$, and the mutually coupled species produce one another from their singleton sources.
- For $K_2=0<K_0$, if $\alpha>0$, then $E\equiv0$, $\beta>0$, $P\equiv0$ and $H=C\alpha-\beta A$ is affine. If $\alpha=0<\beta$, then $P\equiv0$ and $x=A/D$ followed by $f_2=0$ gives one positive pair for every $z>0$. Thus disconnection requires $\alpha=\beta=0$, the absence of both losses at the source shared by the two eliminated species.
- If all three pairs were disconnected and some pair were of the first type, its singleton production terms would preclude both other pairs from being of the first type. In each other pair the fixed species supplies a production term, whereas the first type requires $A=C\equiv0$. Those pairs must therefore have both shared-source losses absent. It follows that $D,E$ of the first pair are constant, so $PQ-DE$ is nondecreasing and its positive domain is an interval. If all three pairs were of the second type, again all shared-source losses would be absent. Then $H=PQ-DE$ is nondecreasing and its negative domain is an interval. Both contradictions apply also when a double boundary root of $H$ in $(0,\infty)$ separates graph components in a particular projection.

This supplies a connected graph or an exceptional pair for every system under consideration. Species permutations use the same order on inputs and outputs and preserve the Jacobian spectrum and local degree. Section 7 of the manuscript

## 3. Multiplicity and stability on the connected graph

On its open interval $I$, write $(x,y)=\phi(z)$ and $g(z)=f_3(\phi(z),z)$. The graph is real analytic and $\det L>0$. The determinant identity here is $\det J_f=\det L\,g'(z)$ at each equilibrium. If $g\equiv0$ every equilibrium lies on the graph continuum and $r=s=0$. Otherwise its zeros are isolated. At each zero, the complex implicit function theorem for the first two equations gives a holomorphic graph on the complex torus near that zero. Its local algebra after eliminating $x,y$ is the one-variable algebra of $g$. Thus the first nonzero Taylor order $m$ of $g$ equals the isolated complex intersection multiplicity.

The degree on the graph is the scalar crossing degree of $g$. Indeed, $(f_1,f_2,z)$ is an orientation-preserving local chart at the root. In those coordinates $f=(u_1,u_2,\widetilde f_3(u,z))$ and the homotopy replacing the last component by $\widetilde f_3(0,z)=g(z)$ preserves the zero set locally. For $g(z_0+t)=a t^m+O(t^{m+1})$, the degree is zero for even $m$ and $\operatorname{sgn}(a)$ for odd $m$. A singular attractor must have degree $-1$, hence odd $m\ge3$ with $a<0$.

For the converse, consider an isolated singular graph zero. The positive principal minor $\det L$ gives two strictly stable eigenvalues and one simple zero. Use the physical time in coordinates $(u,t)=((x,y)-\phi(z),z-z_0)$. There are smooth matrix and row functions $A_*(u,t)$ and $b_*(u,t)$ such that
$$
 \dot t=g(z)+b_*(u,t)u,\qquad
 \dot u=(A_*(u,t)-\phi'(z)b_*(u,t))u-\phi'(z)g(z).
$$
At the origin $A_*=L$ and $b_*=b=\partial_{(x,y)}f_3$. Put $M=L-\phi'(z_0)b$. The transformed linearization is block triangular with diagonal blocks $M$ and $0$. Hence $\det M=h_2>0$, since $\det L>0$ and the other order-two principal minors are nonnegative. Take a $C^{m+1}$ local center manifold $u=h(t)$ tangent to $u=0$. Invariance is $h'(t)\dot t=(A_*-\phi'b_*)h(t)-\phi'g$. At each order $j<m$, using the previous vanishing coefficients makes the left hand side zero and reduces the right hand side to $Mh_j$. Invertibility of $M$ gives $h_j=0$. At order $m$ this gives $Mh_m=\phi'(z_0)a$, so $h(t)=aM^{-1}\phi'(z_0)t^m+O(t^{m+1})$. The reduced dynamics therefore satisfy
$$
 \dot t=a\bigl(1+bM^{-1}\phi'(z_0)\bigr)t^m+O(t^{m+1})=a\,\frac{\det L}{\det M}\,t^m+O(t^{m+1}).
$$
The equality is the matrix determinant lemma. The factor is positive, so the reduced scalar field attracts from both sides exactly at a downward crossing. The center-manifold stability reduction applies because the transverse eigenvalues are strictly stable. Every downward crossing is therefore locally asymptotically stable, whether simple or singular. An upward crossing is unstable. An even-order zero cannot attract from both sides. [Carr, center manifold reduction](https://doi.org/10.4249/scholarpedia.1826)

## 4. Exceptional fibers

If $K_0=K_2=0$, after the $x$ substitution the zero equations are $H(z)=0$ and $F_3(y,z)=0$ with $y,z>0$. When $H\equiv0$, the reduced map has an identically zero component, so every isolated zero has degree zero and no zero is regular. If $H\not\equiv0$, each fiber lies at a root of $H$ of degree at most two, and $F_3$ has degree at most two in $y$ on that fiber.

Degree-zero tests here can be made in $(f_1,y,z)$ coordinates, a local diffeomorphism since $\partial_x f_1=-D_1<0$. Homotope the last two components to their restriction to $f_1=0$ by eliminating their dependence on the first coordinate. On that restriction, multiplication of the last two components by positive functions gives $(H,F_3)$ and preserves local degree. These changes preserve zeros and regularity. The input chart reverses orientation, which is immaterial for testing zero degree. A repeated $H$ root has degree zero in the pair map, since a shift of its first component to the side without a nearby root removes all local solutions. For simple $H$, a double $F_3$ root has degree zero by shifting the second component to the side without a nearby root on the fixed fiber. If the fiber polynomial is identically zero, the points lie on a continuum. Thus there are no singular attractors in the exceptional case. At a regular zero (1) gives
$$
 \operatorname{sgn}\det J_f=\operatorname{sgn}\bigl(H'(z)\,\partial_y F_3(y,z)\bigr).
$$
Two simple positive equilibria on the same fiber have opposite determinant signs. There are at most four regular equilibria in total and at most one stable one per fiber. This already gives the bounds for $r=0,1,3,4$.

For $r=2$, the remaining case is one regular positive root on each of two fibers. The identities $CD=QA=0$ and $\alpha E=\beta P=0$, together with production and consumption in each row, give exactly two forms. If $D\equiv0$, then $\alpha>0$, $E\equiv0$, $\beta>0$, $P\equiv0$ and $A,C>0$, forcing $Q\equiv0$. Here $H=C\alpha-\beta A$ is affine. If $D\not\equiv0$, then $C\equiv0$, $Q>0$, $A\equiv0$, $P>0$, $\beta=0$, $E>0$ and $\alpha=0$. The first form has at most one regular fiber. The second has $x=(P/D)y$, $H=PQ-DE$ and the physical third row on a fiber is
$$
 a(z)y^2+b(z)y+c(z),\quad
 a=c_3P/D,\quad b=c_2-c_6z+(c_1-c_5z)P/D,\quad c=c_0-c_4z.
$$
At a root the derivative of this polynomial has the same sign as $\partial_y F_3$. Suppose the two determinants had the same sign, either both positive or both negative. Since the two simple $H$ roots $z_1<z_2$ have opposite $H'$ signs, the fiber derivatives at the two roots have opposite signs, so a negative fiber derivative occurs at one of them. If $c_3>0$, that derivative would force another simple positive root on the same fiber, by positivity at large $y$, contradicting $r=2$. Hence $c_3=0$, each fiber polynomial is $b(z_i)y+c(z_i)$ with derivative $b(z_i)$, the values $b(z_1),b(z_2)$ have opposite signs, and $b(z_i),c(z_i)$ have opposite nonzero signs. If $b(z_1)>0>b(z_2)$, then $c(z_1)<0<c(z_2)$, contradicting monotonicity of $c$. If $b(z_1)<0<b(z_2)$, this contradicts the fact that $Db$ has degree at most two with nonpositive quadratic coefficient and nonnegative constant coefficient, so $Db/z$ is nonincreasing on $(0,\infty)$. Therefore the two determinants have opposite signs and $s=1$ in the split-fiber case with $r=2$; this excludes both $(2,0)$ and, among all-nondegenerate networks, $(2,2)$. (Corrected 2026-12-03: the earlier version treated only two positive determinants.) Every argument concerns only roots strictly within the orthant, including when a fiber polynomial has a boundary root.

## 5. The dense starting sign and the joint exclusions

With all 21 coefficients strictly positive, the graph in §2 extends to $z=0$ with $x(0),y(0)>0$. At that point $g(0)>0$ because the loss in the third row is proportional to $z$ and $c_0>0$. When all positive zeros are regular, the first crossing is downward and signs alternate, so $u$ upward crossings require at least $2u$ simple positive zeros. Hence $u\le2$ by BKK. Each coefficient corresponds to adding or removing one species at its source, so all 21 can be varied independently in $\mathcal U_{49}$. For an arbitrary field in that universe, any regular positive-determinant roots persist with their signs in disjoint neighborhoods under small perturbations of the 21 coefficients to strictly positive values. In that dense field, vary $c_0$ slightly within the positive rates. This translates $g$ by a constant and by Sard's theorem almost every shift makes every positive zero regular. The perturbed field has at most two positive-determinant roots, so the original field has at most two. Some additional roots in the perturbation can approach a boundary or infinity. [Sard, Theorem 4.1](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/sard.pdf)

In sparse fields a graph may start at a positive $z$ endpoint, diverge as $z\downarrow0$, or extend to $z=0$ with $g(0)=0$. A finite extension at $z=0$ has $g(0)\ge0$ by the sign of production there. Even the limit can be negative if the concentrations diverge. For the $(2,1)$ witness, the positive graph is $x=z$, $y=(1+z^2)/(2z)$ and $g(z)=2z-3z^2/2-1/2$, with $g(0+)=-1/2$. The dense persistence argument rules out three positive determinants even in these sparse cases. In particular $(3,0)$ would need three positive determinants, and $(5,2)$ would require three because five simple roots exhaust the multiplicity cap on a connected graph. The exceptional case has $r\le4$.

On the connected graph, successive **sign-changing** zeros alternate. Even-order zeros are ignored in that order. The graph interval contains the full segment between any two of its positive equilibria, so there is no boundary gap on which to lose a crossing. The BKK inequality permits at most one singular crossing of either sign, since each costs at least three units. There are two cases.

- With no singular crossing, let $d,u$ be the counts of downward and upward simple crossings. Then $s=d$, $r=d+u$, $|d-u|\le1$, $u\le2$ and $r\le5$. For $r=0,1,2,3,4,5$ the respective sets of possible values of $s$ are $\{0\},\{0,1\},\{1\},\{1,2\},\{2\},\{3\}$.
- With one singular crossing, $r\le2$. For $r=0$ the lone crossing contributes zero or one stable equilibrium. For $r=1$ two crossings alternate and give exactly one stable equilibrium. For $r=2$ three crossings alternate and give one or two stable equilibria. In particular, two upward regular equilibria force an intervening downward crossing, which is a singular attractor if there are only two regular equilibria. This rules out $(2,0)$ on the graph in addition to the independent exclusion on exceptional fibers.

Thus the stated bounds hold for all $r,s$, including the listed excluded pairs. Requiring every positive equilibrium to be nondegenerate removes the singular-crossing case. The exact witnesses below attain both upper-bound tables.

**[T0: Heuristic]** Before drawing the $(2,0)$ conclusion, the Python stress test screened 8,000 dense, sparse, restricted and escape-biased coefficient fields and 4,000 separate exceptional-fiber samples. It also screened 4,000 fields with a deliberately disconnected projection, including systems with boundary equilibria at the gap endpoints. In the fiber samples, 1,812 systems had one simple positive equilibrium per fiber. No $(2,0)$ candidate appeared. The graph and fiber arguments supply the exclusion. 

## 6. Exact restricted witnesses

**[T2: Exact Symbolic]** The archive lists integer rates, physical ODEs, rational isolating boxes, determinant signs and all four Routh–Hurwitz signs evaluated at each positive equilibrium. Its replay rebuilds the physical field from the explicit reactions, checks rank three, verifies the quadratic reactant and restricted product cap, and counts all positive zeros using exact elimination and Sturm isolation. For each nondegenerate unstable zero, the negative characteristic constant term certifies a positive real eigenvalue. A common positive scaling of all rates changes only the time unit and scales the Jacobian eigenvalues and the center coefficients by that positive factor.

The $(1,0)$ example is $f=(2yz-xz-xy-x,\ xz-yz,\ xy-yz+3y-z)$. The first two equations give $x=y=z-1$, $z>1$, and $f_3=z-2$. For $(3,1)$ divide its integer-rate field by $4$. The first two equations give
$$
 x=z-\frac{1}{4z},\qquad y=\frac{xz}{z+1},\qquad z>\frac12.
$$
The sum of the three equations is $25+24x+32y-55z$. Its restriction to the graph is $(z-1)(z-2)(z-3)/(z(z+1))$, giving crossings $+,-,+$ in derivative order. Thus both examples use sparse $\mathcal U_{42}$ fields, and both have entirely regular positive equilibria.

For the two singular constructions, the unscaled fields share the form
$$
 f_2=xz-y-yz,\qquad f_1+f_3=1+(p-z)y-(d+z)x,\qquad
 D(z)=2z^2+(d+1-p)z+d.
$$
At a positive equilibrium, $(x,y)=((1+z)/D,z/D)$. Both denominators below are strictly positive on $\mathbb R$, by their negative discriminants and positive leading coefficients. This row addition and substitution preserve zeros and their multiplicities locally, since the two solved equations have an invertible $(x,y)$ derivative block at all $z>0$. The dynamic coefficients in the table come from the original three equations, with no row addition in the dynamics.

| Pair | $(d,p)$ | $f_3$ before time scaling | Exact eliminated expression |
|:---|:---|:---|:---|
| $(0,1)$ | $(1/4,9/4)$ | $4/5+9y/40-z/10-11yz/10$ | $D f_3=-(z-1)^3/5$ |
| $(2,2)$ | $(5/2,159/20)$ | $21/100+2019y/2000+xy/800-7z/5-yz$ | $D^2 f_3=-(z-1)^3(2240z^2-2784z+525)/400$ |

The real roots of the quadratic factor of the $(2,2)$ witness are simple and lie one each in $(0,1)$ and $(1,2)$, by the exact Sturm counts in the replay. Both lifts pass strict Routh–Hurwitz. The archive's $4000$-scaled field includes $AC\to BC$ at rate $4000$ and $AB\to BC$ at rate $5$, balancing the quadratic production with the required losses. All other terms have single-species restricted lifts. The $(0,1)$ field is scaled by $40$ and uses compensated quadratic production through $AC\to BC$ and $BC\to AC$. The exact reaction lists for both fields are in the archive.

For each triple root, use $t=z-1$ and write the center manifold as $(x,y)=\psi(t)$. The verifier solves $\psi'(t)f_3=f_{1,2}$ through degree three, starting with the kernel tangent of the physical Jacobian. At each successive degree it adds the unique coefficient found by inverting the transverse linear block. The following are the transverse characteristic polynomials and cubic coefficients **before** common time scaling. Both $c_1$ and $c_2$ vanish in each reduced Taylor expansion $\dot t=c_1t+c_2t^2+c_3t^3+O(t^4)$.

| Pair | Triple root | Transverse characteristic polynomial | $c_3$ | Local degree of $f$ |
|:---|:---|:---|:---|---:|
| $(0,1)$ | $(8/5,4/5,1)$ | $\lambda^2+(423/100)\lambda+213/50$ | $-10/213$ | $-1$ |
| $(2,2)$ | $(40,20,1)$ | $\lambda^2+(1077/40)\lambda+236339/2000$ | $1900/236339$ | $+1$ |

Both transverse eigenvalues have strictly negative real parts in each example. The unique positive zero of $(0,1)$ is a singular attractor. The singular zero in $(2,2)$ repels on its center manifold, lying between the two hyperbolic attractors in $z$. In particular, the two regular determinants are both negative, so these two equilibria disprove the alternation assertion of Theorem 1 as stated in Tang–Zhang v1, which orders the nondegenerate positive steady states under the hypothesis that there are at least two. On a connected graph the alternation applies to the full list of sign-changing equilibria. [Tang–Zhang v1, Theorem 1](https://arxiv.org/html/2608.01116v1#S3)

## 7. Fixed reaction set and minimum reaction counts

Fix a reaction set with rank three and positive rates. Select three independent reaction vectors as the columns of $V$, write their rate vector as $k$, and hold all other rates fixed with field $f_{\rm rest}$. On the orthant, the diagonal matrix $M(x)$ of the three selected source monomials is invertible. The physical steady-state equation is equivalent to
$$
 k=\mathcal K(x):=-M(x)^{-1}V^{-1} f_{\rm rest}(x),
 \qquad f(x;k)=V M(x)(k-\mathcal K(x)).
$$
At a zero, $J_f=-V M(x)D\mathcal K(x)$. Sard's theorem applied to the smooth map $\mathcal K$ on the orthant gives arbitrarily close rate vectors $k$ for which every positive equilibrium is regular, with the three rates still positive. Every chosen stable equilibrium of the original system has degree $-1$ in a disjoint positive ball. Those degrees persist and give at least one negative determinant in each ball after regularization. The determinant criterion makes each such root Hurwitz. The perturbation stays on the same reaction set in either universe, even at a singular attractor.

In the all-regular table, $s$ stable equilibria require at least $2s-1$ regular positive equilibria for $s=1,2,3$. Consequently any reaction set attaining $s$ stable equilibria, including singular ones, must support at least $2s-1$ regular positive equilibria at some rate vector. For one regular equilibrium one needs at least four sources, since the matrix of net coefficients grouped by source must have rank three and a positive vector in its kernel. With four sources the kernel is a line, so two positive equilibria must have proportional monomial vectors. The source exponent differences must span $\mathbb R^3$ for a regular equilibrium, since any missing direction gives a curve of equilibria by multiplicative concentration scaling. Taking logarithms of those monomial ratios then gives uniqueness. At five sources, the exact five-source theorem gives at most two regular positive equilibria. Thus at least six reactions are required for two attractors. For three attractors, the project's exact exclusion of five regular positive equilibria with at most seven reactions gives the lower bound of eight. That exclusion uses the common-support bound for at most six sources and the exact seven-reaction enumeration with the 46 residual certificates at seven sources. [Five-source proof](../../search/numerical/phase2c_five_source_proof.md) · [Seven-reaction exclusion](../../search/algebraic/m7_s7_close46.py) · [Six-reaction exclusion](../../search/m7_u42_four/m6_s6_exclude.py)

The witnesses $(1,1),(3,2),(5,3)$ have respectively four, six and eight reactions, and all are in $\mathcal U_{42}$. Therefore
$$
 m_{\min,49}^{\rm stab}(s)=m_{\min,42}^{\rm stab}(s)=2s+2,\qquad s=1,2,3.
$$

## 8. Forward-time existence

In $\mathcal U_{42}$ let $M=x+y+z$. Every bimolecular source contributes a nonpositive term to $\dot M$, so on the nonnegative orthant $\dot M\le C_0+C_1M$ for finite $C_0,C_1\ge0$. Mass action preserves the nonnegative orthant. The Grönwall bound and polynomial ODE continuation give global forward existence, and $\dot x_i\ge-x_iD_i$ preserves strict positivity for positive initial data.

In $\mathcal U_{49}$ the three unit-rate reactions $AB\to ABC$, $AC\to ABC$, $BC\to ABC$ give $(\dot x,\dot y,\dot z)=(yz,xz,xy)$. Their reaction vectors span $\mathbb R^3$ and the diagonal solution from $(a,a,a)$ is $(a,a,a)/(1-at)$ for $a>0$, with blowup at $1/a$.

## Replay

Run from the repository root:

~~~sh
python3 -B proofs/stability/verify_joint_rs.py --read-only --minimality
~~~

This replays all ten stored exact integer-rate $\mathcal U_{42}$ witnesses (`joint_rs_witnesses.json`) and, with `--minimality`, also replays the exact six- and seven-reaction exclusions (`m6_s6_exclude.py --replay`, `m7_s7_close46.py --replay`).
