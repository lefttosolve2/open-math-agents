# A homogeneous monostable convex polyhedron needs at least ten faces

Let $N$ be the minimum number of faces of a full-dimensional homogeneous convex polyhedron with exactly one stable face and nondegenerate face equilibria. The certificate gives **$10\le N\le14$**. The lower bound excludes all 286 unlabeled rooted trees on nine faces. The upper bound uses the integer support planes in Reshetov’s published 14-face example. The bounds leave the cases of ten through thirteen faces open. [Reshetov, *A unistable polyhedron with 14 faces*, Appendix A](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces)

## Running the certificate

The upstream sandbox uses Python 3.12 and NumPy 2.2.6. Run with assertions enabled in a clean environment, using the default numerical target and no `NINE_*` research overrides. All geometric data, numerical starting vectors, integer row generators and final arithmetic checks are in the program.

```sh
OPENBLAS_NUM_THREADS=1 python -I run.py
```

A complete run checks each recorded case and prints `Missing trees []` followed by `{"interval": ["10", "14"]}`. A failed reconstruction or sign check stops the run. NumPy proposes multipliers. Acceptance requires exact integer inequalities, including a strictly positive separation margin.

## Why nine faces suffice for the lower bound

Place the volume centroid at zero. Write $P=\{x:a_i\cdot x\le1\}$ with one inequality per facet and $K=P^\circ=\operatorname{conv}\{a_i\}$. The perpendicular foot on the plane of facet $i$ is $a_i/\|a_i\|^2$. A stable foot is in the relative interior. Under the nondegeneracy assumption every other foot strictly violates some inequality $j$. Call $j$ a blocker of $i$. The inequality $a_i\cdot a_j>\|a_i\|^2$ implies $\|a_j\|>\|a_i\|$. Thus every maximal blocker path reaches the unique stable facet.

A counterexample with fewer than nine faces could be enlarged one face at a time. At any vertex $v$, choose a unit vector $u$ in the interior of its outer normal cone, with $u$ nonparallel to $v$. The planes $u\cdot x=u\cdot v-\epsilon$ cut off just this vertex for all sufficiently small positive $\epsilon$. Every old face retains a relatively open patch and the single new facet shrinks to $v$. The centroid converges to zero, since the removed volume tends to zero in a bounded body. Old unstable feet keep their strict violations. The old stable foot keeps positive slack on the other old planes and has positive limiting slack on the cutting plane because that plane touches only $v$. The foot on the new plane tends to $(u\cdot v)u\ne v$, hence lies outside the shrinking new facet. All the stability decisions are strict. Iterating gives exactly nine facets and preserves homogeneous density. This argument also applies at nonsimple vertices.

## From polyhedra to a finite cover

Choose the distance of each label to the root in the directed blocker graph. Among blockers one layer nearer the root, choose a parent maximizing the child–parent dot product. The chosen edges form a shortest-path tree. A vertex two or more layers nearer cannot block the child, and every competitor in the preceding layer satisfies the weak comparison with the parent. Ties permit either consistent choice. Normalize the root to unit length, put $X_{ij}=a_i\cdot a_j$, and relax all strict blocker comparisons to weak ones. The resulting Gram matrix satisfies $X\succeq0, X_{00}=1, |X_{ij}|\le1$.

A rooted tree is a root together with an unordered multiset of rooted child trees. Recursing on total size enumerates exactly the rooted trees; sorting the child encodings gives their canonical strings. The verifier compares its 286 distinct strings against this enumeration at size nine and checks each parent index. Marking a second vertex in this encoding distinguishes precisely the orbits under root-preserving automorphisms. All tree comparisons respect these automorphisms.

For a nonnegative affine depth with mean one and maximum $B$, Brunn–Minkowski gives a concave cube root of its survival function $L(t)$. When its minimum is zero, $L(t)\ge(1-t/B)^3$ for $0\le t\le B$; integration gives $B\le4$. Applied to the slacks $s_i=1-a_i\cdot x$, this gives $0\le s_i\le4$, $ -P/3\subseteq P$, and, by polarity, $ -K/3\subseteq K$. For each linear combination $w$ of normals and each $i$, some label $j$ consequently has $w\cdot(a_i+3a_j)\le0$. A minimizing $j$ also has $w\cdot(a_k-a_j)\ge0$ for every $k$. When a branch omits $i$ itself, the barycentric identity below has zero coefficient at $i$, giving a witness among the other labels. Ordinary binary interval splits include equality on both sides.

The outer split chooses a minimizer of $a_0\cdot a_j$. A root-to-label chain of $d$ blockers bounds the opposite root projection by
$$
       -a_0\cdot a_j\le \cos(\pi/(d+1))^{d+1}\qquad (d\ge1).
$$
For positive projection, multiply the cosine bounds for the successive length ratios by the cosine of the final angle to $-a_0$. The angles sum to at least $\pi$; concavity of log cosine and its monotonicity give the stated bound. Nonpositive projections need no estimate. At depths through three the largest bound is $1/4<1/3$. Such labels cannot realize the required opposite support. The moment cap below bounds each coefficient of the opposite-root barycenter by $2/5$ (indeed $10/27$). For the three largest depth envelopes $A,B,C$, the support average is at most $(2A+2B+C)/5$.

For a single depth-four vertex $a$ with a single depth-five child and no deeper vertices, tilt the test direction to $w=-a_0-\tan(9^\circ)e$, where $e$ follows the horizontal component of $a$ (choose any horizontal unit vector when that component vanishes). Write $n=|a|$, $\theta=\angle(a,a_0)$, and $F=-\cos\theta-\tan(9^\circ)\sin\theta$. The two deep supports are at most $nF,n(F+\sec9^\circ)/2$, the latter by the blocker ball of radius $n/2$ centered at $a/2$. Also $n\le\cos(\theta/4)^4$. Shallow support is at most $C=\sec(9^\circ)\cos(171^\circ/4)^4$. Thus it suffices to bound three possibilities, namely $C$, the contribution of one deep value of weight $2/5$ with the balance at $C$, and that of both with this weight and the balance at $C$. The program checks all 1,800 closed intervals of width $0.1^\circ$ with outward rational cosine bounds. Machin’s arctangent identity and alternating series enclose $\pi$. Each resulting upper bound is below $w\cdot(-a_0/3)=1/3$.

The remaining cases use whole-tree Gram or barycentric contradictions, or enumerate all possible root minimizers up to the marked-tree symmetries. The checker regenerates alternatives at each support split. Tree 254, root minimizer 7, uses $w=2a_0+5a_1$. Among the eight nonroot labels take an unordered pair attaining the two smallest projections and a third label with the next smallest. There are $\binom82\cdot6=168$ alternatives including ties. Since the root coefficient vanishes and all other barycentric weights are at most $2/5$, the opposite-root projection is at least the corresponding weighted sum of these three projections with weights $2/5,2/5,1/5$. The integer Gram checks cover 165, and the moment replay must cover exactly the three remaining outcome keys `4,8,7`, `7,8,4`, `7,8,6`. The final set comparison requires either a whole-tree exclusion or coverage of every root-minimizer orbit for each of the 286 trees.

## Facet moments and the physical Gram matrix

Let $V$ be the volume, $F_k$ a face, $H_k=|F_k|/(V\|a_k\|)$, and $E_k$ uniform area expectation on $F_k$. Thus $H_k/3$ is the volume fraction of the cone from the origin to that face. Let $S_{ki}=H_kE_k s_i$, $T_{kij}=H_kE_k(s_i s_j)$, $M_{ij}=\sum_k T_{kij}$, and $C_{ij}=a_i^\mathsf{T}\Sigma a_j$, with $\Sigma=E_P(xx^\mathsf{T})$. Applying divergence to constant vectors times $1,s_i,s_i s_j$ gives
$$
\sum H_k a_k=0,\qquad \sum S_{ki}a_k=-a_i,\qquad
\sum T_{kij}a_k=-a_i-a_j.
$$
Applying it to $x$ times the same polynomials gives $\sum H_k=\sum S_{ki}=3$ and $M_{ij}=3+5C_{ij}=5E_P(s_i s_j)-2$. Thus $S_{ki}/3$ are barycentric coefficients of $-a_i/3$, with $S_{ii}=0$. To bound the facet mass, the derivative at zero of $L^{1/3}$ is $-H_k/3$; integrating the cube of its tangent gives $1\le3/(4H_k)$ and hence $H_k\le3/4$.

The variance interval is $1/15\le C_{ii}\le3/5$. For its lower end, decompose into cones from any $v\in F_i$. A uniform point has form $v+t(Y-v)$, with $Y$ a mixture of uniform base points and independent $t$ of density $3t^2$. Integration gives $EY=-v/3, EYY^\mathsf T=5\Sigma/3$, hence $15\Sigma\succeq vv^\mathsf T$. For the upper end compare $L$ to $(1-t/4)_+^3$. Their integrals agree and concavity gives at most one crossing from above to below. Integrating against $2t$ yields $E_P s_i^2\le8/5$. Consequently $10/3\le M_{ii}\le6$; mixed totals lie in $[4/3,6]$ by the affine-product bound below and Cauchy–Schwarz.

Multiplying a necessary Gram inequality by any nonnegative scalar moment factor preserves its sign. Each such factor times $X$ is positive semidefinite. Further matrix constraints follow by taking the moment matrix of a vector of affine functions on a face and its Kronecker product with $X$. Equalities can be tested at every Gram coordinate. This construction makes the tests linear in the variables $X,H_kX,S_{ki}X,T_{kij}X$, with additional cubic moments where specified. Dropping the common-factor and rank-three requirements enlarges the set being excluded.

## Exact reconstruction

A Gram leaf supplies nonnegative integer weights for its required quadratic inequalities. The negative of their sum must be positive definite, verified by integer elimination; pairing with the nonzero physical Gram matrix yields the contradiction. Barycentric leaves use the same argument on several blocks coupled by the representation equalities.

For larger branches the record stores the indices of selected equality, inequality and matrix rows together with a compact numerical seed. The program rebuilds coefficients from the geometry, uses numerical affine and cone projections to reconstruct candidate multipliers, rounds scalar weights to integers and checks every required nonnegative sign. A reconstructed matrix multiplier is formed as $L L^\mathsf T$ with integer $L$. The final residual is accumulated against the original integer rows. For each Gram coordinate the residual bound uses known scalar intervals and mass totals, taking extremes by allocating admissible mass to coefficients in sorted order. It uses $X_{00}=1$, $0\le X_{ii}\le1$ and $-1\le X_{ij}\le1$. A strictly negative exact upper bound contradicts the nonnegativity of the same weighted sum. The numerical seed is a compact substitute for a stored dual; the exact check is required on every successful replay.

## The upper endpoint

The verifier intersects all nonsingular triples among the 14 support planes $n\cdot x=n\cdot n$, retaining feasible vertices in rational arithmetic. A strictly positive dependence among four spanning normals certifies boundedness. It checks 24 vertices, each incident to three faces, identifies all 14 facets, and fans each facet into triangles about its vertex average. Coning those triangles to zero gives the volume and first moment, and hence the exact volume centroid. Of its 14 perpendicular projections, precisely one is strictly interior to its facet; all the others have a strictly negative slack. This establishes the upper endpoint for uniform density.

## Appendix A. Three facet bounds from one localization argument

For a nonnegative affine depth $h$ vanishing on the selected facet and normalized by $E_P h=1$, define
$$
 W_h(g)=\lim_{\epsilon\downarrow0}\epsilon^{-1}E_P[g\,1_{\{h<\epsilon\}}].
$$
Parallel sections give $W_{s_k}(g)=H_k E_k g$ for each continuous $g$. The bounds used here are
$$
 W_h(f)\le(10/9)E_P f,\quad
 W_h(fg)\le(31/20)E_P(fg),\quad
 W_h(b^2)\le(21/10)E_P b^2.
$$
The first two require nonnegative affine factors. The third allows any real affine $b$. In particular $\mu_{ki}=S_{ki}/3\le10/27$, and $100T_{kij}\le31(M_{ij}+2)$. For a vector $V_0$ of the constant one and selected slacks, put $B_k=H_kE_k(V_0V_0^\mathsf T)$. Every coordinate has volume mean one, so $5E_P(V_0V_0^\mathsf T)=\sum_k B_k+2J$, with $J$ all ones. The signed estimate gives $21(\sum B_k+2J)-50B_k\succeq0$ and therefore its Kronecker product with $X$ is positive semidefinite.

**Reduction to interval densities.** Use the two-function Lebesgue localization lemma of Kannan, Lovász and Simonovits. For lower semicontinuous integrable functions on $\mathbb R^d$ with two strictly positive integrals, both stay strictly positive on some segment with weight the $(d-1)$st power of a nonnegative affine function. Here $d=3$. [Kannan, Lovász and Simonovits, *Isoperimetric problems for convex bodies and a localization lemma*, Discrete & Computational Geometry 13 (1995), 541–559](https://doi.org/10.1007/BF02574061)

Suppose one of the three claimed constants fails, choose $c$ strictly between the stated constant and the violating ratio, and choose a sequence $\epsilon\downarrow0$ with positive expectation of $\psi=G(1_{\{h<\epsilon\}}-c\epsilon)$, where $G$ is the relevant nonnegative function. At each fixed $\epsilon<1$, choose $0<\delta<E_P\psi$ and localize the two functions $\psi-\delta\pm n(h-1)$. They are lower semicontinuous in the interior of $P$. Extend them by zero outside and by the smaller of zero and the interior lower limit on the boundary. This preserves lower semicontinuity and both volume integrals. A successful segment intersects the interior; trim its outside portion and reparameterize. The boundary has zero interval length. Normalizing the needle to probability gives $E\psi\ge\delta$ and $|E(h-1)|\le\|\psi-\delta\|_\infty/n$.

Extract a subsequence as $n\to\infty$ using compactness of the endpoints in $P$ and normalizing the larger endpoint of the affine weight to one. The measures converge weakly. The closed slab majorizes the open one and its weighted indicator is upper semicontinuous, so the limit still has expectation at least $\delta$ for the closed-slab expression and has mean depth one. A point or constant-depth needle has $h=1$ and cannot satisfy this positive inequality. Orient the interval by increasing depth, writing $h=l+(v-l)U$, $0\le U\le1$. Its density and first two moments are
$$
 q_r(U)=\frac{3(1-U+rU)^2}{D},\quad D=1+r+r^2,\quad
 m=EU=\frac{1+2r+3r^2}{4D},\quad m_2=EU^2=\frac{1+3r+6r^2}{10D}.
$$
The endpoint parameter $r$ ranges over $[0,\infty]$, with infinity understood by continuity. One has $0\le l\le\epsilon$, $v\ge1$ and $1/(v-l)=m/(1-l)$. The closed slab occupies initial interval length at most $\epsilon m/(1-l)$.

As $\epsilon$ decreases these densities are compact in the uniform norm. For each nonnegative affine factor, normalize its needle mean to one. Its two endpoint values are bounded by four since $1/4\le m\le3/4$; take a convergent subsequence. Each limiting factor is positive throughout the open interval, so its product has positive mean. For a signed square normalize $E_q b^2=1$. Both coefficients of $b$ are bounded since $|E_q b|\le1$ and $\operatorname{Var}_q U$ has a strictly positive minimum in this compact family. The shrinking-slab estimate therefore gives in the limit
$$
 c\le m q_r(0)\,G(0)/E_{q_r}G .
$$
This step allows the selected needle and the functions on its unit-interval parameter to vary with $\epsilon$.

**Scalar checks.** A nonnegative affine function has $f(U)\ge f(0)(1-U)$. Thus the two upper bounds to check are $m q_r(0)/(1-m)$ and $m q_r(0)/E(1-U)^2$. They are respectively
$$
 \frac{3(1+2r+3r^2)}{D(3+2r+r^2)},\qquad
 \frac{15(1+2r+3r^2)}{2D(6+3r+r^2)} .
$$
For $10/9$, clearing denominators gives $10r^4+30r^3-21r^2-4r+3\ge0$. At $r=1/2+t$ this is $10t^4+50t^3+39t^2+5t/2+1/8$. For $t\ge0$ it is positive; for $t=-u$, $0\le u\le1/2$, it is at least $14u^2-5u/2+1/8>0$. For $31/20$ the polynomial is $31r^4+124r^3-140r^2-21r+36$. In descending powers of $t=r-7/10$ its coefficients are $31,1054/5,10577/50,1953/250,26751/10000$. For $t=-u$, $0\le u\le7/10$, it is at least $63u^2-8u+2>0$.

For $b=b_0+aU$, minimize $E b^2$ over $a$ to obtain $b(0)^2/E b^2\le m_2/(m_2-m^2)$. Clearing the positive denominator of $21/10-m q_r(0)m_2/(m_2-m^2)$ gives, up to positive constant, the polynomial
$$
 P(r)=21r^6+105r^5-45r^4-42r^3+15r^2+5r+1 .
$$
On $[a,b]$ substitute $r=(a+bt)/(1+t)$, $t\ge0$, and multiply by $(1+t)^6$. On $[0,1/2]$ the descending coefficients are $179/64,493/32,703/16,219/4,125/4,17/2,1$; on $[1/2,1]$ they are $60,170,196,128,923/16,581/32,179/64$. At $r=1+t$ they are $21,231,795,1248,984,380,60$. All are positive. These three polynomial checks contradict the choice of $c$ in their respective cases.

## Appendix B. Ray, range and mixed-moment constraints

If $D=\max_k a_k\cdot w=a_p\cdot w>0$, the primal point $v=w/D$ is in $F_p$. The root is a maximizer for its own direction. For a child in a singleton depth layer with all deeper labels its descendants, earlier nonparent layers cannot block, its chosen parent maximizes in the preceding layer and descendants have smaller norms. These comparisons certify its parent's ray. Other support choices are explicitly branched or constrained by certified Gram comparisons.

Fan a facet into triangles from $v$. For affine corner values $d,b,c$ the triangle has first moment $m=(d+b+c)/3$ and second moment $t=(d^2+b^2+c^2+db+dc+bc)/6$. For values in $[0,4]$, $3m\ge d$, $2t\ge dm$, and $2t\le(d+6)m-2d$. For all signed affine values $8t+2dm-d^2-9m^2=(b-c)^2/3\ge0$. Averaging and Jensen retain the inequalities over the whole facet. For nonnegative affine $f,g$, the same triangle formulas give $4E_p(fg)\ge g(v)E_p f+f(v)E_p g$ by discarding nonnegative corner products. Substitution of slacks, their complements, or signed combinations when allowed, uses off-diagonal $T$ entries. Multiplying by $H_pD$ clears the ray denominator, and rational tangents bound squares from below.

If a nonconstant affine slack on a polygon attains both $0,U$, its one-dimensional density is concave by parallel chord lengths. Decompose that piecewise-linear density into a mixture of triangular densities with mode $b\in[0,U]$ by matching its slope drops and its two endpoint values. Their first and second moments are $(U+b)/3,(U^2+Ub+b^2)/6$. Thus $6t\ge9m^2-3mU+U^2$. Any known value $d$ gives $U\ge d$, hence $6t\ge27m^2/4+\max(0,d-3m/2)^2$. At a zero common to two faces this applies to the corresponding face slack. In particular when a projected foot violates precisely one other halfspace, the segment from that foot to a relative interior point of its face crosses the blocking line with the other inequalities strict, proving the needed adjacency.

For any log-concave probability and nonnegative affine $f,g$, the affine-product estimate is $E(fg)\ge(2/3)Ef\,Eg$. Here are details of its reduction. Normalize both means to one, let $\phi=f-g$ and $\psi=(2/3)(f+g-1)-fg$. In a counterexample $E\psi>0$. Localize $\psi-\delta\pm n\phi$ as in Appendix A, multiplying by the original log-concave density. For the uniform bodies and continuous affine-product densities used here the same extensions and compactness apply. The resulting interval density is log-concave, being the product of an affine power and a restricted log-concave density. Weak limits remain log-concave by the defining set inequality applied to shrinking neighborhoods. The limiting needle has equal means $m$ and $E\psi\ge\delta>0$. On an interval $[0,1]$ with mean $u$ and variance $\sigma^2$, one has $3\sigma^2\le u(1-u)$. To see this, compare to the truncated exponential with the same mean. Its parameter varies continuously and strictly increasingly in mean from zero to one. Concavity of the log-density difference and equal mass and mean give signs minus, plus, minus for the density difference, unless the densities coincide. Integrating against the quadratic vanishing at the two crossings shows that the original variance is no larger. For density proportional to $\exp(tx)$ the required inequality reduces to $4+t^2+t\sinh t-4\cosh t\ge0$, whose even coefficients vanish through degree four and equal $(2n-4)/(2n)!$ for degree $2n\ge6$. The law at $t=0$ is uniform. Weak limiting laws on a segment can equivalently be smoothed by convolution with a short uniform interval, rescaled to $[0,1]$, and passed to the limit. The endpoint slope bounds for two nonnegative affine functions of common mean $m$ imply their slope product is at least $-m^2/[u(1-u)]$. Hence $E(fg)\ge2m^2/3$ and $E\psi\le-(2/3)(m-1)^2$. A point law gives the same conclusion. This proves the estimate in the cases used here.

The affine-product estimate gives $C_{ij}\ge-1/3$. It also explains the auxiliary cone constraints. For $q=1-u\cdot x\ge0$ the four-dimensional body $x\in P,\ 0\le t\le q(x)$ has horizontal centroid $-\Sigma u$. Its cone fraction above $F_k$ is $H_kE_kq(1+a_k^\mathsf T\Sigma u)/4$. In dimension $d$ the survival tangent argument gives cone fraction at most $1/(d+1)$. Taking $u=t a_i$, $-1/3\le t\le1$, and $A=(1-t)H_k+tS_{ki}$ gives $A(1+tC_{ki})\le4/5$. The linear interval and reciprocal-chord bounds on $-1/3\le C_{ki}\le3/5$ yield linear scalar tests, including $H_k+2S_{ki}\le4$ and $4S_{ki}+M_{ki}\le8$.

With two independent heights $0\le t\le s_i(x),\ 0\le u\le s_j(x)$ the five-dimensional cone fraction is $T_{kij}E_P(s_k s_i s_j)/[5(E_P s_i s_j)^2]$. Apply the affine-product estimate under density proportional to $s_j$ and then under uniform density to get $E_P(s_k s_i s_j)/E_P(s_i s_j)\ge4/9$. The cone bound $1/6$ implies $8T_{kij}\le3M_{ij}+6$. Affine blends of slacks and complements remain admissible heights. Products with known scalar intervals can be bounded linearly by expanding $(x-l_x)(y-l_y)\ge0$ and its upper-endpoint variants. The same reasoning applies on each facet with its own area measure. Polygonal and solid Berwald moment bounds used for higher powers follow from the monotonicity of $(\binom{d+p}{d} E f^p)^{1/p}$ for nonnegative concave $f$ on a $d$-dimensional convex body. [Berwald, *Verallgemeinerung eines Mittelwertsatzes von J. Favard für positive konkave Funktionen*](https://zbmath.org/?q=ti%3A%22Verallgemeinerung+eines+Mittelwertsatzes%22)

For the optional cubic moment $U_{ki}=H_k E_k s_i^3$, divergence gives $\sum_k U_{ki}a_k=-(3/5)(M_{ii}+2)a_i$ and $\sum_k U_{ki}=6E_P s_i^3-3E_P s_i^2$. Nonnegative polynomials $s_i(s_i-r)^2$ and $(4-s_i)(s_i-r)^2$ give additional scalar tests. Berwald and $E_P s_i^2\le8/5$ give $E_P s_i^3\le2E_P s_i^2$. All these identities and inequalities hold for the actual body before any conic relaxation.


For the additional first-moment products, the exact matrix identity is $S^2+S=4H\mathbf1^\mathsf T$, with $H$ the column of facet masses. Indeed $\sum_k S_{ki}s_k(x)=3+a_i\cdot x=4-s_i(x)$ pointwise by divergence. Integrating over $F_j$ and multiplying by $H_j$ gives the $(j,i)$ entry. Summing over a subset of $j$ and applying the endpoint product bounds to the paired partial column sums gives linear rows even when only some moment columns are represented. Other interval rows use lower and upper bounds for Gram coordinates certified by positive-definite separation under the current branch. Lifting those bounds is valid for every nonnegative moment factor. This permits the same direction or slack index to occur in several rows without treating its independently bounded occurrences as distinct geometric quantities.

One box inequality uses both marginal variances, $4M_{ij}-M_{ii}-M_{jj}+4\ge0$. Equivalently, $4E(fg)\ge E f^2+E g^2$ for two nonnegative affine functions of equal means. The equal-mean localization argument above applies with $\psi=f^2+g^2-4fg$. On the interval put $u=EU$, $p=u(1-u)$, $\sigma^2=\operatorname{Var}U$ and let the common mean be $m$. With centered slopes $A,B$, the required difference is $2m^2+(4AB-A^2-B^2)\sigma^2$. The coefficient achieves its minimum on the corners of the slope box since it is separately concave. Equal endpoint slopes give a nonnegative coefficient and opposite endpoints give $-m^2(1+2p)/p^2$. It suffices to prove $(1+2p)\sigma^2\le2p^2$ for the truncated exponential of the same mean, by the two-crossing variance comparison.

For density proportional to $\exp(2tU)$, write $a=\coth(t)-1/t$. Then $p=(1-a^2)/4$ and $\sigma^2=(1/t^2-1/\sinh^2 t)/4$. Multiplying $2p^2-(1+2p)\sigma^2$ by $64t^4\sinh^4(t)$ yields an even series with vanishing constant, quadratic and quartic coefficients. For degree $x=2n\ge6$, its coefficient times $(2n)!/2^{2n}$ is
$$
 4^n(x^2-13x+16)/8+x(x-1)(x-2)(x-5)/2+4x(x-1)+6x-8.
$$
This equals zero for $n=3,4$, equals 420 for $n=5$, and is positive for $n\ge6$. The case $t=0$ follows directly from uniform variance $1/12$. This proves the box inequality.
