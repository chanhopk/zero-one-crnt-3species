# The zero-mixed subclass has a sharp bound of three

The zero-mixed subclass consists of systems of the form

$$
f_i(x)=A_i+\sum_{j\ne i}P_{ij}x_j-x_i\left(D_i+\sum_{j\ne i}K_{ij}x_j\right),\qquad i=1,2,3,
$$

with all 18 coefficients nonnegative. The claim concerns the number of nondegenerate positive zeros. Here is a human proof for independent review. The mixed volume and the sharpness fixture have exact symbolic replays in `zero_mixed.py`.

## 1. Reduction to strictly positive, regular data

Any given finite set of nondegenerate positive zeros persists under sufficiently small coefficient perturbations by the implicit function theorem. First perturb within the zero-mixed support to make all 18 coefficients strictly positive. Then perturb the three positive constants so that every real zero is regular and no zero lies on a coordinate plane. For the latter step, write $f(x)=A+g(x)$ and choose $-A$ outside the union of the critical values of $g$ and the images of the three coordinate planes. By Sard's theorem and the lower dimension of each plane, this exceptional set has measure zero. A real regular zero is also isolated and simple as a complex zero. This perturbation preserves the existence of each selected positive nondegenerate zero; the proof uses it only for a root-count bound. [Sard's theorem and the Brouwer degree](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf)

Take $R$ larger than every $A_i/D_i$ and $P_{ij}/K_{ij}$. Then $f_i>0$ on $x_i=0$ and $f_i<0$ on $x_i=R$ in the closed cube, and there are no positive zeros with any coordinate at least $R$. The linear homotopy with $(R/2)\mathbf{1}-x$ keeps these strict face signs. The Brouwer degree of $f$ in the open cube is therefore $-1$, and its number of positive zeros is odd because each zero contributes $+1$ or $-1$. [Brouwer degree and the local index formula](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf)

## 2. There is a real torus zero outside the positive orthant

Fix one coordinate, say $x_1=t\ge0$, and seek zeros of $f_2,f_3$ with $x_2=-v<0$, $x_3=-w<0$. Their equations are equivalent to

$$
w=\frac{A_2+P_{21}t+(D_2+K_{21}t)v}{P_{23}+K_{23}v},\qquad
v=\frac{A_3+P_{31}t+(D_3+K_{31}t)w}{P_{32}+K_{32}w}.
$$

All denominators are strictly positive. Each fraction has positive coefficients. Substituting the first into the second gives $v=(C+Ev)/(F+Hv)$ with $C,E,F,H>0$. Hence $Hv^2+(F-E)v-C=0$ has exactly one positive simple root. The resulting pair $(v(t),w(t))$ varies continuously for $t\ge0$. Each fraction is a weighted average of the ratios of constant coefficients and of linear coefficients in its other variable. Both ratios grow at least linearly in $t$, in each fraction. Consequently $v(t),w(t)$ each grow at least linearly in $t$, and

$$
f_1(t,-v(t),-w(t))=A_1-D_1t+(K_{12}t-P_{12})v(t)+(K_{13}t-P_{13})w(t)>0
$$

for all sufficiently large $t$. Define the **missing component** on a coordinate face as the value of $f_i$ at the unique pair where $x_i=0$, the other two coordinates are negative, and the other equations vanish. If any missing component is negative, continuity supplies a zero with that one coordinate positive and the other two negative. None of the missing components can equal zero by the regular-data reduction. It remains to treat the case where all three are positive.

### 2.1. Positive missing components imply an all-negative zero

Write $G_i(u)=f_i(-u)$ on $u\ge0$ and introduce the auxiliary polynomials

$$
G_i^\epsilon(u)=A_i+D_i u_i-\epsilon u_i^2-\sum_{j\ne i}(P_{ij}+K_{ij}u_i)u_j,
\qquad \epsilon>0.
$$

Call a point on the boundary **saturated** if each present coordinate satisfies $G_i^\epsilon=0$ and every absent coordinate satisfies $G_i^\epsilon\le0$.

- The origin is unsaturated because $A_i>0$ for every $i$.
- On each axis there is exactly one positive equilibrium $r_i$, the positive root of $A_i+D_i r_i-\epsilon r_i^2=0$. It diverges as $\epsilon\downarrow0$. The missing components $A_j-P_{ji}r_i$ are then strictly negative for all sufficiently small $\epsilon$.
- A point on a two-coordinate face with present coordinates $u_i,u_j>0$ satisfying both present equations stays uniformly bounded as $\epsilon\downarrow0$. Indeed, $(P_{ij}+K_{ij}u_i)u_j\le A_i+D_i u_i$ gives $u_j\le\max(A_i/P_{ij},D_i/K_{ij})$, and exchanging $i,j$ bounds $u_i$. Any limit as $\epsilon\downarrow0$ solves both unregularized equations and still has both coordinates positive. If either vanishes, the other present equation or the constant at the origin has a strictly positive value. By the preceding unique-pair result the limit is the face's unique pair. Its missing component is strictly positive. Compactness therefore excludes saturated two-coordinate equilibria for all sufficiently small $\epsilon$.

Fix any sufficiently small $\epsilon>0$. Suppose $G^\epsilon$ has no interior zero. Set

$$
H^{\epsilon,\delta}_i(u)=u_iG_i^\epsilon(u)+\delta,
\qquad \delta>0.
$$

Choose a cube $[0,R_\epsilon]^3$ containing the axes equilibria in its low faces and with $A_i+D_i R_\epsilon-\epsilon R_\epsilon^2<0$ for all $i$. The map $H^{\epsilon,\delta}$ has strictly inward face signs for all sufficiently small $\delta>0$, so its degree is $-1$ by the same linear homotopy as before. Any limit of its zeros in the cube as $\delta\downarrow0$ satisfies $u_iG_i^\epsilon(u)=0$. If a limiting coordinate is zero, its component must satisfy $G_i^\epsilon(u)\le0$, since all the approximating zeros have $u_i>0$ and $G_i^\epsilon(u)=-\delta/u_i<0$. Thus, under the supposition, the only possible limits are the three saturated axis points.

At each axis point the Jacobian of $H^{\epsilon,0}$ is triangular after putting the present coordinate first. Its diagonal consists of $r_i(D_i-2\epsilon r_i)<0$ and the two strictly negative missing components. The implicit function theorem gives exactly one nearby zero for small $\delta$ with determinant sign $-1$. It is in the open cube because the missing coordinates obey $u_j=-\delta/G_j^\epsilon(u)>0$, and the present coordinate stays near $r_i\in(0,R_\epsilon)$. By compactness these three local zeros exhaust the zeros for sufficiently small $\delta$. Their local degrees sum to $-3$, contradicting the degree $-1$ of the cube. Thus $G^\epsilon$ has a positive zero.

These positive zeros are uniformly bounded as $\epsilon\downarrow0$. The same bound $u_j\le\max(A_i/P_{ij},D_i/K_{ij})$ applies for every $i\ne j$, because the additional loss terms are nonnegative. A subsequential limit is a nonnegative zero of $G$. It cannot have any zero coordinate by the regular-data reduction, so $-u$ is an all-negative zero of $f$.

## 3. Upper bound and sharpness

Li–Wang (1996), Theorem 1.1, bounds the number of isolated zeros in the complex torus, counted with multiplicity, by the mixed volume for arbitrary coefficients. Here the mixed volume is $5$. The regular real zeros used in the proof are simple and hence isolated in the complex torus. The theorem applies even if the system has other, positive-dimensional complex components. The exterior zero leaves at most four positive zeros. The odd count from the cube degree gives at most three. Persistence from Section 1 extends the bound on nondegenerate positive zeros to all nonnegative coefficients, including degenerate specializations. [Li–Wang (1996), Theorem 1.1](https://www.math.kth.se/math/GRU/2007.2008/SF2716/PAPERS/BKK.Li.pdf#page=1)

Sharpness follows from the exact system

$$
f_1=6+8y-x-xy-24xz,\quad f_2=6+8x-y-xy-24yz,\quad f_3=1-z\bigl(1+(x+y)/2\bigr).
$$

Its first two equations give $f_1-f_2=(9+24z)(y-x)$. At every positive zero, $x=y=t$ and $z=1/(1+t)$. The remaining scalar equation, multiplied by $1+t$, is $-(t-1)(t-2)(t-3)=0$. All three roots are positive and simple. The independent difference direction has eigenvalue $-(9+24z)$, and the two-dimensional Jacobian on $x=y$ is nonsingular by the scalar simple-root condition and $\partial_z f_3=-(1+t)\ne0$. The exact verification gives two asymptotically stable zeros and a 12-reaction realization with product molecularity at most two.

The unrestricted-sign control in `zero_mixed.py` has supports contained in the same six-monomial templates and has five distinct positive simple roots. The two missing-component arguments above use strict coefficient signs, and the control fails those hypotheses. Perturbing its missing coefficients within the allowed supports preserves its five simple positive roots.

## Exact elimination data

The individual Euclidean polytope volumes are $1/2$, the three pairwise Minkowski sums each have volume $6$, and the triple sum has volume $43/2$. Their alternating sum is $43/2-18+3/2=5$. With $x=N_1/D_1$, the two cleared equations each have generic bidegree $(2,2)$ in $(y,z)$ and total degree three. The quadratic resultant in either projection has generic degree six. In the $z$ projection its extraneous base-point factor is

$$
L(z)=(a_1a_6-a_2a_5)z-a_0a_5+a_1a_4,
$$

from $N_1=D_1=0$. For quadratic coefficients $(A,B,C)$ and $(D,E,F)$ in $y$, the resultant is $(AF-CD)^2-(AE-BD)(BF-CE)$. In $z$ these three minors have degrees $3,2,4$, respectively, and the computed leading coefficient is nonzero generically. Dividing by $L$ leaves a quintic. The $y$ projection follows by interchanging the second and third species. On coefficient specializations the degree may drop or a resultant may vanish identically. The bound above covers such cases via perturbation and BKK.
