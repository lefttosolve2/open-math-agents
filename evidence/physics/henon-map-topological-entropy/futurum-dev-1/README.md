# Entropy of the classical Hénon map

**Theorem.** Let $H(x,y)=(1+y-ax^2,bx)$ with $a=7/5$, $b=3/10$, and let $K$ consist of the points with bounded full orbit. Let $p$ be the positive root of $ap^2+(1-b)p=1$. Then
$$
h_{\rm top}(H|_K)\le\log\rho,\qquad
\rho=\frac{2ap+\sqrt{(2ap)^2+4b}}{2}.
$$

**Corollary.** Combining the theorem with the cited lower bound gives the following closed interval in natural logarithms per iterate.
$$
                   0.46469 \le h_{\rm top}(H|K) \le 0.65427061442106 .
$$
The upper proof gives the sharper symbolic bound $\log\rho$, where $\rho$ is the modulus of the unstable eigenvalue at the positive fixed point. The graph certificate uses 6,451 boxes and 19,649 edges. It charges the loss in the norm of a product of three derivatives to the middle box. An analytic inequality there gives zero error at the fixed point even when its box has positive width.

| Bound | Value | Source |
|---|---:|---|
| Classical upper | $\log 2\approx0.69314718$ | Newhouse (1988), Friedland–Milnor |
| Announced certified upper ends | 0.657, 0.65583, 0.655675, 0.6545 | Other open pull requests on this problem (claim values only; not reviewed here) |
| Upper bound proved here | $\log\rho<0.65427061442106$ | Theorem and exact endpoint check |
| Cited strict lower bound | 0.46469 | Newhouse, Berz, Grote and Makino (2008), used without recomputation |

The constants in Section 3 have approximate values $p\approx0.631354477089505$, $\rho\approx1.923738858153407$, $\kappa\approx0.545571641575799$ and $\log\rho\approx0.654270614421058074$.

Run `python3.12 -I -B -O run.py`. The program builds and checks the certificate from scratch using only the Python standard library. Its last stdout line is the contents of `claim.json`. Before the second score audit was added, a test with only `run.py` copied to a fresh directory took 0.48 s and 26.7 MiB peak resident memory on arm64 macOS with Python 3.12.8. With all audits enabled, the same isolated test took **0.83 s** and **27.9 MiB** peak resident memory. The entire stdout matched the claim byte for byte and the directory still contained only the script after execution.

## 1. The bounded orbits

Set $a=7/5, b=3/10, q=1-b$. In coordinates $(x,z)=(x,y/b)$ the map is
$$
            F(x,z)=(1+bz-ax^2,x).
$$
On a full orbit write $z_i=x_{i-1}$. For a bounded orbit put $M=\sup_{i\in\mathbb Z}|x_i|$. The recurrence implies $a x_i^2\le 1+(1+b)M$, so $aM^2\le1+(1+b)M$. The positive root in this last inequality is $10/7<3/2$, as checked by `audits`. Thus both coordinates of every bounded full orbit are strictly inside the square with endpoints $\pm3/2$. This also proves that a point outside the square has unbounded forward or backward orbit.

There is at most one full bounded orbit which stays in $x\le-1$, and that orbit, if present, is fixed. Indeed, for two such full sequences write $d_i=x_i-\tilde x_i$. Subtraction of their recurrences gives
$$
      2a|d_i|\le a|x_i+\tilde x_i|\,|d_i|
                    = |b d_{i-1}-d_{i+1}|\le (1+b)\sup_j |d_j|.
$$
Taking the supremum and using $2a>1+b$ proves equality of the two sequences. The shifted sequence $(x_{i+1})_{i\in\mathbb Z}$ also solves the recurrence and stays in $x\le-1$. Uniqueness applied to these two sequences gives $x_i=x_{i+1}$ at each time, so the state $(x_i,x_{i-1})$ is fixed. This argument removes the negative saddle, whose derivative would preclude the asserted expansion bound on all of $K$.

For an invariant probability $\mu$, put $E=\{x>-1\}\cap K$. If $\mu(E)=0$, invariance and invertibility give $\mu(F^{-j}E)=0$ for each $j\in\mathbb Z$. Their countable union has measure zero. Every point in its complement stays in $x\le-1$ at every integer time, so the uniqueness argument gives zero metric entropy for this measure.

## 2. A finite graph containing the other recurrent orbits

At grid size $n$, use the disjoint cells with coordinate index $\lfloor (v+3/2)n/3\rfloor$, for $0\le i<n$. This assigns each internal boundary to the cell on its right. The top endpoint of the grid is outside $K$. All interval bounds on a cell use its **closure**. For a source $(i,j)$, its possible successor is $(k,i)$, since the new second coordinate is exactly the old first coordinate. Use every $k$ between the floors at the minimum and maximum of $1+bz-ax^2$ on the closed source, intersected with the grid indices. This contains the uniquely assigned edge of every true orbit, including orbits on grid lines.

Here is the calculation in `successors`. Put $d=2n, l=6i-3n, m=6j-3n$. The two coordinate intervals have respective numerators $[l,l+6],[m,m+6]$ over $d$. For an endpoint with square numerator $S$ and second-coordinate numerator $Z$, the image index is
$$
       \left\lfloor (25d^2+3Zd-14S)/(120n)\right\rfloor .
$$
For the lower image endpoint use $S=\max(l^2,(l+6)^2), Z=m$. For the upper use $S=\max(0,l,-l-6)^2, Z=m+6$.

Starting with the entire $16\times16$ square, `prune` removes vertices having no incoming or no outgoing edge in the current set. Each deletion round preserves every full bounded orbit, since its immediate neighbors were present before deletion. Doubling the grid replaces each remaining box with all four children. Unique index assignment is consistent between these nested grids. The code repeats through $n=512$. Stopping a pruning round early only enlarges the cover.

At the final resolution `graph` takes the forward-reachable set from all boxes whose right $x$ endpoint exceeds $-1$. Denote this graph by $G$. For an ergodic invariant probability $\mu$, either $\mu(x>-1)=0$ and almost every orbit stays in $x\le-1$ at every integer time, or $\mu(x>-1)>0$. In the second case the backward ergodic theorem gives visits to $x>-1$ at arbitrarily negative times almost surely. Consequently every index of the full orbit belongs to $G$. Forward reachability suffices even when a graph has several strongly connected components. In the first case Section 1 gives zero entropy.

## 3. An analytic bound at the positive saddle

Use Euclidean norm in the linearly scaled coordinates $(x,\sqrt b\,z)$. The derivative in these coordinates and its operator norm are
$$
 A(x)=\begin{pmatrix}-2ax&\sqrt b\\\sqrt b&0\end{pmatrix},
 \qquad L(x)=\frac{2a|x|+\sqrt{(2ax)^2+4b}}2 .
$$
The formula follows from the eigenvalues of a symmetric matrix with determinant $-b$. Write
$$
 p=\frac{\sqrt{q^2+4a}-q}{2a},\qquad
 \rho=L(p),\qquad
 \kappa=\frac{2a}{\sqrt{(2ap)^2+4b}\,(q+2ap)} .
$$
The fixed point has consecutive coordinates $(p,p)$. Its expanding eigenvalue is $-\rho$. All the bounds below concern the operator norm on the whole tangent plane.

Define $P_0(x,z)=\kappa(x+bz)$. Its one-step increment is $\kappa(1-qx-ax^2)$. Write
$$
       B_0(x)=\log(L(x)/\rho)+\kappa(1-qx-ax^2).
$$
For $x\ge0$, the derivative of $\log L(x)$ on this half-line is $2a/\sqrt{(2ax)^2+4b}$, which is decreasing. The tangent line of $\log L$ at $p$ bounds the function from above. Its slope equals $\kappa(q+2ap)$. Substituting that line and using $1-qp-ap^2=0$ gives
$$
                       B_0(x)\le -a\kappa(x-p)^2 .                 \tag{1}
$$
The exact cancellation in (1) allows the certificate to reach $\log\rho$ with a finite grid. Away from $p$ the code can also use the defining expression for $B_0$.

## 4. The three-step inequality

Given a middle state $(x,z)$, write $y=1+bz-ax^2$, so that three consecutive first coordinates are $z,x,y$. Define
$$
 T(z,x,y)=\frac{\|A(y)A(x)A(z)\|}{L(y)L(x)L(z)},\qquad
 S_0(x,z)=B_0(x)+\tfrac13\log T(z,x,y).
$$
Submultiplicativity gives $0<T\le1$, with strict positivity by invertibility. The order of multiplication starts with the earliest coordinate on the right.

For **any** invariant probability $\mu$ on $K$, invariance lets one shift the triple back by one time step and integrate each of its three single-step logs at the middle time. The integral of $P_0\circ F-P_0$ vanishes. These facts give the exact identity
$$
 \tfrac13\int \log\|DF^3\|\,d\mu
                     =\log\rho+\int S_0\,d\mu .                 \tag{2}
$$
Indeed, $A(y)A(x)A(z)$ is the three-step derivative starting at the preceding state. The three terms $\log L(z),\log L(x),\log L(y)$ have the same integral, so the definition of $T$ gives (2) after the coboundary integrates to zero. No independence of successive triples is needed.

For negative $x$, $B_0$ can be positive. At the negative fixed point $p_-$ the polynomial drift vanishes and $|p_-|=p+q/a>p$. Thus $B_0(p_-)=\log(L(p_-)/\rho)>0$. There $T=1$ because all three factors are the same symmetric matrix. This explains why Section 1 removes this orbit. Even on $G$ the one-step estimate alone is insufficient. On the actual period-two orbit of Section 5, the two drifts sum to zero and the checker verifies $L(x)L(z)>\rho^2$. Hence the sum of the two $B_0$ values is strictly positive. Strict contraction of the ratio $T$ on excursions such as this one supplies the negative term in the score.

For every vertex $s$ of $G$, `score` produces an integer $w_s$ majorizing $100000 S_0$ on the whole box. Section 5 details the computation. The graph checker constructs a vertex potential $v_s$ by successive maxima from zero, then verifies separately on **every edge**
$$
                         w_s+v_t\le v_s .                       \tag{3}
$$
Of the 6,451 boxes, 1,311 have strictly positive primary integer score $w_s$. The maximum potential is 171,938 in these integer units. For the potential constructed by the relaxation, validity depends only on (3). For any orbit coded in $G$, summing (3) bounds the cumulative score by a bounded endpoint difference. Equivalently for an invariant probability carried by these orbits, integrate the assigned potential before and after the step, obtaining $\int S_0\,d\mu\le0$.

More explicitly, in the second case of Section 2, almost every forward orbit has an assigned path $s_0,s_1,\ldots$ in $G$. Since $v\ge0$,
$$
  100000\sum_{i=0}^{n-1}S_0(F^i u)
    \le\sum_{i=0}^{n-1}w_{s_i}
    \le v_{s_0}-v_{s_n}\le\max_s v_s .
$$
After division by $100000n$ the limsup is at most zero. Birkhoff's theorem identifies the limit with $\int S_0\,d\mu$ for ergodic $\mu$, since $S_0$ is continuous on $K$.

**Additional remark (uniform operator bound).** The measure argument for the theorem uses (2) and (3) directly. There is also a uniform operator bound on every full orbit coded in $G$. For $n\ge3$, write $\ell_i=\log L(x_i)$ and $T_i=T(x_{i-1},x_i,x_{i+1})$. For each residue class modulo three, group the derivatives with indices $0,\dots,n-1$ into the disjoint complete triples centered at $1\le i\le n-2$ in that class and the leftover single factors. Submultiplicativity gives an upper bound of $\sum_{i=0}^{n-1}\ell_i$ plus the sum of $\log T_i$ over the selected centers. Average these three bounds. The result is
$$
    \log\|DF^n\|\le\sum_{i=0}^{n-1}\ell_i+
                       \tfrac13\sum_{i=1}^{n-2}\log T_i .
$$
On adding the two missing endpoint terms, the right side changes by a uniformly bounded amount because $T$ is positive and continuous on compact $K$. By the definition of $S_0$, the resulting expression equals $n\log\rho+\sum_{i=0}^{n-1} S_0(x_i,x_{i-1})$ minus the telescoping increment of $P_0$. The potential bound (3) and boundedness of $P_0$ now give $\|DF^n\|\le C\rho^n$ with a single finite $C$. The same estimate covers $n=1,2$ by increasing $C$.

**Completion of the theorem.** For an ergodic measure carried by paths in $G$, write $\lambda_1\ge\lambda_2$ for the Lyapunov exponents. The multiplicative ergodic theorem gives the almost sure limit of $(3m)^{-1}\log\|DF^{3m}\|$ as $\lambda_1$. Both $DF$ and its inverse are bounded on $K$, so these normalized logs are uniformly bounded. More explicitly let $f_n(u)=\log\|DF^n(u)\|$ and $a_n=\int f_n\,d\mu$. The chain rule and submultiplicativity give $f_{n+m}\le f_n+f_m\circ F^n$. Integrating and using invariance gives $a_{n+m}\le a_n+a_m$. Each $f_n$ is continuous and bounded on $K$. Moreover, taking $M\ge1$ bounding the norms of both the derivative and its inverse there gives $|f_n|/n\le\log M$. Oseledets and bounded convergence therefore give $\lim_n a_n/n=\lambda_1$. Fekete's lemma identifies this limit with $\inf_{n\ge1}a_n/n$ (also the integrated subadditive conclusion of Kingman's theorem). Taking $n=3$ and applying (2) gives
$$
             \lambda_1\le \tfrac13\int\log\|DF^3\|\,d\mu
                          \le\log\rho .
$$
The constant determinant gives $\lambda_1+\lambda_2=\log b<0$, so at most one exponent is positive. Ruelle's inequality gives $h_\mu\le\max(0,\lambda_1)\le\log\rho$. The remaining fixed orbit has zero entropy. The variational principle on compact $K$ and ergodic decomposition give the claimed topological bound.

For use of Ruelle's compact-manifold formulation, $F$ agrees near $K$ with a smooth sphere diffeomorphism. First swap the coordinates, then scale the first by $b$, then add $1-a z^2$ to the first where $z$ denotes the second coordinate after the swap. The orthogonal swap extends to the sphere under stereographic projection. The last two operations are time-one flows of the smooth fields $((\log b)x,0)$ and $(1-az^2,0)$. Multiply each field by a smooth compactly supported cutoff equal to one on a neighborhood of the compact union of the required flow arcs from a closed neighborhood of $K$ at the respective stage. These flows then extend by the identity at infinity and agree with the prescribed map near $K$. The extension has the same derivative cocycle there and the same metric entropy for measures supported there.

## 5. Arithmetic and independent checks

The primary verifier represents every finite interval by Python integer endpoints divided by $D=2^{60}$. The independent verifier below uses rational endpoints. There are no floating-point operations on the certificate path. Python integers and the numerator and denominator of `Fraction` have arbitrary precision, so intermediate products, squares, and powers do not wrap. The largest grid is $512^2$ before pruning, and a potential update runs at most 100 times. The program uses one process and one thread of computation.

* `rat`, `mul` and `div` round minima down and maxima up by integer division. Products and quotients use all four endpoint pairs. For division the denominator interval is strictly positive and the numerator may have either sign or straddle zero. For fixed denominator the quotient increases in the numerator. At each numerator endpoint the quotient is monotone or constant in the positive denominator, so the four corners include both extrema. Applying floor to each scaled quotient for the lower bound and ceiling for the upper bound encloses them in every sign case. `add` and `sub` combine endpoints exactly. `magnitude` bounds the absolute value, including zero when the interval crosses zero. `square` squares these nonnegative endpoints with outward division by $D$. For a nonnegative scaled endpoint $e$, the exact scaled square root is $\sqrt{eD}$. Integer square root rounds down and adding one to the upper result rounds outward. Negative lower radicands fail explicitly.
* `P`, `RHO`, `KAPPA` enclose the constants in Section 3. `image` encloses the next first coordinate. `norm1` evaluates $L$. For $r>0$, $\log r\le4096(r^{1/4096}-1)$ by $\log t\le t-1$. `log_upper` takes twelve outward upper square roots followed by the exact affine operation. This works on both sides of one. `score` evaluates the defining upper bound for $B_0$ and, on nonnegative cells, takes its minimum with the analytic bound (1).
* To check `triple_ratio`, put $l=-2az,m=-2ax,r=-2ay,s=\sqrt b$. Direct multiplication gives entries $e=r(ml+b)+bl, f=s(rm+b), g=s(ml+b), h=bm$. For a real matrix with rows $(e,f),(g,h)$ its largest singular value is
  $$
  \tfrac12\big(\sqrt{(e+h)^2+(f-g)^2}+\sqrt{(e-h)^2+(f+g)^2}\big).
  $$
  Indeed the two radicands equal the squared Frobenius norm plus and minus twice the determinant, hence their roots are the sum and absolute difference of the singular values in some order. The calculation encloses the numerator and divides by an enclosure of the positive denominator. Capping the ratio at one and its log at zero uses submultiplicativity. Finally `score` rounds $10^5(B_0+\log T/3)$ **up** from these upper bounds. Rounding can weaken (3), never strengthen it.
* `audits` independently recomputes image extrema and index floors using exact fractions on every finest-grid first-coordinate interval, at both extreme second-coordinate intervals. It also checks a genuine period-two orbit. Subtracting the period-two equations gives $x+z=q/a$ for unequal roots, and the two values are $(q\pm\sqrt{4a-3q^2})/(2a)$. The code checks separation and both returns by enclosure overlap as a consistency check. Independently, the two-step derivative has trace $4a^2xz+2b=4q^2-4a+2b=-76/25$ and determinant $b^2$. Exact characteristic-polynomial signs place its larger multiplier modulus in $(3,3.1)$, below $\rho^2$.
* For the reported rational upper endpoint $u$, `audits` checks $\sum_{j=0}^{24}u^j/j!>\rho_{\rm upper}$, hence $\log\rho<u$. As a negative control, at $v=0.65427$ it instead bounds $e^v$ **above** by the sum through degree 20 plus $v^{21}/(21!(1-v/22))$. That upper bound is below $\rho_{\rm lower}$. Thus the positive fixed point itself violates a putative uniform Lyapunov certificate at 0.65427. The present proof reaches the Lyapunov floor and leaves open a smaller entropy bound.

### Independent verification on every edge

The second path in `audit_scores` starts from rational coordinate endpoints $3i/N-3/2$, the map parameters, $G$ and the primary potential. It computes its own $p,\rho,\kappa$ bounds (starting with $p=2/(q+\sqrt{q^2+4a})$) and scores. The comparison uses the **same potential** as (3), with zero numerical tolerance.

1. `sqrt_bracket` encloses $\sqrt{r}$ between $k/P$ and $(k+1)/P$, with $P=10^{24}$ and $k=\lfloor\sqrt{\lfloor rP^2\rfloor}\rfloor$. The remaining algebra in the base score uses exact fractions. For a coordinate interval $[l,u]$, the nearest absolute value to zero is $\max(0,l,-u)$ and the farthest is $\max(|l|,|u|)$. Monotonicity of $L$ in $|x|$ gives its two bounds. The code bounds the drift above by $1-ql-a\max(0,l,-u)^2$, and multiplies by the appropriate endpoint of the positive $\kappa$ enclosure. On nonnegative cells (1) also applies with a lower bound on the distance to $p$.
2. The three coordinates vary in a rectangular enclosure, with the range of $y$ evaluated directly from $x,z$. In the unscaled coordinates each derivative is a companion matrix with rows $(-2ax,b)$ and $(1,0)$. Its three-factor product is affine in each coordinate separately. By successive linear interpolation, each product in the box is a convex combination of the eight corner products. Convexity of the operator norm gives a rigorous upper bound by the largest corner norm.
3. `audit_triple_norm` evaluates corners by propagating both columns in chronological order using integer matrices scaled by $h=50(2N)^2$. This $h$ clears the slope denominators, checked at runtime, and $bh$ is integral. For product entries $(e,f;g,k)/h^3$ the coordinate change $\operatorname{diag}(1,\sqrt b)$ makes the off-diagonal entries $f/\sqrt b$ and $\sqrt b\,g$ before division by $h^3$. Thus $30h^6$ times the squared Frobenius norm is $30(e^2+k^2)+100f^2+9g^2$. For a scaled-coordinate product $M$, the squared singular values are the roots of $t^2-Jt+b^6=0$, where $J=\operatorname{tr}(M^\mathsf{T}M)$ and $(\det M)^2=b^6$. The larger root increases with $J$. Taking the largest corner $J$ and two outward square roots bounds the numerator of $T$. The denominator is bounded below by the product of the three one-step lower norms.
4. `rational_log_upper` writes a positive rational as $2^e m$ with $1\le m<2$. For $t=(m-1)/(m+1)\in[0,1/3)$, $\log m=2\sum_{j\ge1,\ j\ {\rm odd}}t^j/j$. Through degree 31, each upper bound on a scaled power or term is rounded up using `up`. The remaining tail is bounded by $2(1/3)^{33}/[33(1-1/9)]$. At $t=1/3$ the same series gives rational lower and upper bounds for $\log 2$. Multiplication by $e$ uses the lower bound for negative $e$. The resulting log upper bounds and $\log T\le0$ give a second integer ceiling for $100000 S_0$ on each box. Each ceiling passes (3) on all outgoing edges.
5. `audit_cycles` sends both ends of each periodic-coordinate enclosure through the exact index formula and requires the indices to agree. The positive fixed cell $(363,363)$ has a self-loop and score zero. The period-two cells $(422,174)$ and $(174,422)$ have edges in both directions and primary scores $-24302$ and $22911$, respectively. Their sum is $-1391$.

### What the checker verifies

| Functions and explicit checks | Role in the proof |
|---|---|
| `require` | Raises on any failed condition, including under optimized Python. |
| `ceildiv`, `rat`, `add`, `sub`, `mul`, `magnitude`, `square`, `root`, `div` | Outward primary arithmetic in Section 5. Guards check the square-root domain and positive denominator. |
| `axis`, `successors` (inner `cell`), `prune`, `graph` | Section 2 grid, edges, two-sided pruning and forward reachability. `axis` requires exact grid scaling. |
| `image`, `norm1`, `log_upper`, `triple_ratio`, `score` | Sections 3–4 cellwise enclosure of the drift, one-step and three-step norms and score. `log_upper` checks positivity. |
| `verify_graph` | Constructs a finite nonnegative potential and checks (3) edge by edge. |
| `audits` (including `overlaps`, `multiplier_poly`) | Checks the trapping root and negative-strip uniqueness inequality, exponential upper endpoint and negative control, period-two separation and returns, one-step obstruction, trace and multiplier signs, and independent index ranges. |
| `audit_cycles` (inner `index`) | Requires unique in-range cell assignments, the fixed self-loop, distinct period-two cells, both cycle edges and the two score inequalities. |
| `up`, `sqrt_bracket`, `rational_log_upper` | Independent rational arithmetic, including explicit checks on radicands and log arguments. |
| `audit_scores` (inner `norm_bound`, `describe`), `audit_triple_norm` | Recompute every box bound by the corner calculation above, require integral slopes, and check every independent edge inequality. |

### Cited mathematical inputs

* The **variational principle** applies to the continuous self-map of the compact metric space $K$. **Ergodic decomposition of entropy** for its invariant Borel probabilities expresses metric entropy as the integral of the entropies of the ergodic components. Thus an upper bound for every ergodic probability bounds topological entropy.
* **Birkhoff's theorem** applies to an ergodic invariant probability and the integrable functions $\mathbf{1}_{\{x>-1\}}$ and $S_0$. The inverse map preserves the same measure and is ergodic, giving the backward visits used in Section 2.
* **Oseledets' theorem** applies to the invertible derivative cocycle over the invertible ergodic probability system. The positive parts of the logarithms of the derivative norm and the inverse derivative norm are integrable by compactness. This gives the top norm exponent and the determinant sum with multiplicities. **Fekete's lemma** applies to the finite subadditive sequence $a_n$, bounded below linearly. Equivalently **Kingman's theorem** applies to the measurable subadditive $f_n$ over the same measure-preserving ergodic map, with $|f_n|\le n\log M$.
* **Ruelle's entropy inequality (1978)** applies to an invariant probability for a $C^1$ diffeomorphism of a compact smooth manifold and bounds metric entropy by the integral of the sum of positive Lyapunov exponents, with multiplicities. Section 4 gives a smooth sphere extension agreeing near $K$. The cited lower endpoint is the external numerical input to the corollary.

### Formula review

For a separate check on the index factor, substituting $x^2=S/d^2$ and $z=Z/d$ gives $(n/3)(5/2+3Z/(10d)-7S/(5d^2))$ at grid size $n=d/2$. Clearing denominators gives exactly the real argument of the floor in Section 2. For the product entries, applying the rightmost two symmetric matrices to each coordinate basis vector gives columns $(ml+b,\sqrt b\,l)$ and $(m\sqrt b,b)$. Applying the last matrix gives the four entries in Section 5. The trace/determinant derivation above checks the singular-value formula independently. For (1), write $x=p+s$. The polynomial drift becomes $-(q+2ap)s-as^2$ and the concavity bound contributes at most $\kappa(q+2ap)s$, leaving exactly the claimed negative quadratic. For (2), integration of the log of the centered product cancels three identical one-step integrals against the denominator of $T$ when combined with $B_0$, and invariance cancels the drift. These derivations and the two complete edge checks revealed no discrepancy.

## Sources and provenance

The lower endpoint uses the strict lower bound supplied in the specification from S. Newhouse, M. Berz, J. Grote and K. Makino, *Contemporary Mathematics* **469** (2008), 243–270. The compact invariant-set setting follows Devaney and Nitecki (1979). The previously known general upper bound is $\log 2$ (Newhouse; Friedland–Milnor). Other open pull requests on this problem claim certified upper ends down to 0.6545; only their claim values were consulted. The upper-bound calculation here was derived independently.

For the entropy inequality see D. Ruelle, “An inequality for the entropy of differentiable maps,” *Boletim da Sociedade Brasileira de Matemática* **9** (1978), 83–87. We also use the standard multiplicative ergodic theorem of Oseledets, the Birkhoff ergodic theorem, and the variational principle and entropy decomposition for invariant measures of continuous maps of compact metric spaces.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
