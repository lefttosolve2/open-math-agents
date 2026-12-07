# A two-sided enclosure for the growth constant of fixed polyhexes

Let $H(n)$ count connected $n$-site subsets of the triangular lattice up to translation. This is the count of edge-connected sets of $n$ hexagons, with holes allowed. Rotations and reflections count separately whenever their images are inequivalent under translation. Write $\lambda_H=\lim_{n\to\infty}H(n)^{1/n}$. The existence of the limit is classical. See [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9) and the [problem statement](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals).

**Claim.** The two finite certificates in this directory give the closed enclosure

$$
\boxed{\frac{96}{19}\leq\lambda_H\leq 5.41685}.
$$

Both proofs have strict slack. The exact constant remains open. The lower endpoint repeats [meowalka's width-20 computation in PR #222614](https://github.com/lefttosolve2/open-math-agents/pull/222614). The contribution here is the upper endpoint. One invocation regenerates both proofs, even if the earlier submission is unavailable.

The upper construction uses the marked-set deletion and ownership argument of [futurum-dev, PR #221128](https://github.com/lefttosolve2/open-math-agents/pull/221128), which reports $109/20$. The broader approach is related to [V. Bui's convolution recurrences](https://arxiv.org/abs/2511.00461). We developed the implementation here with OpenAI Codex, including adaptive selection of exclusion layers, normalisation at the anchor, revision of individual rows and a separate check of every proposed geometric inclusion.

## 1. Lift a connected set without changing its size

Use lattice steps $\pm(1,0),\pm(0,1),\pm(-1,1)$. Set $W=20$. The map $\pi(x,y)=x+Wy$ sends these steps bijectively to the six jumps $\pm 1,\pm W,\pm(W-1)$ of a graph on the integers. Call this graph the cylinder.

Take a finite connected set of cylinder vertices with minimum 0. Fix any deterministic spanning tree, put its root 0 at $(0,0)$ and follow each oriented tree edge using the unique lattice step with that projected jump. Each lifted point projects back to its original vertex. The points are therefore distinct, and the lifted tree makes them connected. Two translated lifts project to translated cylinder sets. Since both original sets have minimum 0, that translation in the cylinder must be zero. Thus this construction injects normalized cylinder sets into fixed polyhexes, preserving size.

The cylinder approach is related to [Barequet, Rote and Shalah (2016)](https://doi.org/10.1145/2851485). For this lattice, previous proposals used [width 17](https://github.com/lefttosolve2/open-math-agents/pull/219646) and [width 18](https://github.com/lefttosolve2/open-math-agents/pull/219009). Here the states record the sites each component can still reach in one step. Different past configurations with the same future contacts share a single state. This allows width 20 without storing all connectivity partitions of a window.

## 2. Keep future contacts of each component

Start with 0 occupied and read vertices $t=1,2,\ldots$ in order. Immediately before reading $t$, associate to every occupied component $C$ of the prefix the mask

$$
m(C)=\sum_{\substack{0\leq j<W\\ t+j\text{ adjacent to some site of }C}}2^j.
$$

There are no contacts farther ahead because the longest jump is $W$. Reject a prefix when a component loses its last contact. In a live prefix the highest bit of $m(C)$ is at $\max C+W-t$, since $\max C$ has a jump of length $W$. These bit positions are distinct across components. Sort the masks by decreasing highest bit.

* **Empty step.** Shift every mask one bit to the right. Reject if any mask becomes zero.
* **Occupied step.** Exactly the components with bit 0 set join the new vertex. Shift all masks one bit to the right. Combine the shifted masks of the joining components by bitwise OR with $u=1+2^{W-2}+2^{W-1}$, the three future contacts of the new vertex relative to $t+1$. Keep the other shifted masks separately. The merged mask comes first since its last contact is the farthest possible.

For the prefix consisting of 0 alone the sole mask is $u$. These rules depend only on the masks and preserve their stated meaning by induction. In particular, two components that could both touch a future site stay separate until an occupied step actually joins them.

Every live word of length $k$ has a connected completion obtained by occupying all $W$ vertices from $k+1$ through $k+W$. These form a path via unit jumps, and each previous component has an edge into that block. For fixed $k$ different words give different completed sets. For distinct $k$ the completed sets have different maxima. They all have minimum 0. Section 1 thus gives distinct fixed polyhexes for all these words together.

## 3. Turn finite inequalities into an asymptotic bound

Give an empty step weight 1 and an occupied step weight $x$. For each live state $i$ denote the two successors by $e(i)$ and $o(i)$, using index 0 for rejection. For a vector $v$ set $v_0=0$ and define the nonnegative transfer operator on the live coordinates by

$$
(M(x)v)_i=v_{e(i)}+xv_{o(i)}.
$$

The program constructs a positive integer vector on all live states and checks

$$
96v_{e(i)}+19v_{o(i)}>96v_i
\qquad\text{for every live }i.
$$

There are only finitely many rows. By strictness and continuity there exists $0<y<19/96$ with $M(y)v\ge v$. Iterating the inequality gives $M(y)^kv\ge v$. If $s$ is the start state, the sum of weights of all live length-$k$ words from $s$ is at least $v_s/\max_i v_i>0$ for every $k$. The initial site and final block contribute exactly $W+1$ extra occupied sites. By the injections above,

$$
\sum_{n\geq 1} H(n)y^n
\;\geq\;y^{W+1}\sum_{k\geq 0}\frac{v_s}{\max_i v_i}
\;=\;+\infty.
$$

The power series has radius $1/\lambda_H$ by the root test. Hence $1/\lambda_H\le y<19/96$, which proves the strict lower bound.

## 4. Reproduction and lower-bound arithmetic checks

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. The program needs no data files or network. The final standard-output line is the claimed JSON interval. Diagnostics go to standard error.

* `transfer` packs masks from the least significant field upward, in their sorted order. Every live component has its largest vertex among the last $W$ sites, so $W$ fields suffice. A right shift followed by clearing every field's top bit prevents leakage. Only the last field can equal 1, and that happens exactly when the packed bit length is 1 modulo $W$. The loop removes each joining field and shifts the remaining hit positions down by one field. The hash table compares complete keys and resolves collisions by linear probing.
* `cross_check` exhausts all 4,096 length-12 words at each width from 4 through 9. It compares survival with direct graph connectivity after the solid closing block. A rejected component has no edge to any later vertex, so both outcomes can be tested this way.
* `propose` uses floating-point iteration to find a candidate, then rounds to integer weights. The proof needs no estimate of an eigenvalue or of the rounding error. Any inadequate candidate fails the subsequent exact test.
* `certify` checks positivity, the zero sink and all row inequalities. Before using unsigned 64-bit arithmetic, it verifies with Python integers that $(96+19)\max_i v_i<2^{64}$. This bounds both products, their sum and the right-hand side. Subtraction for the minimum slack occurs only after the corresponding strict comparisons have passed.

The width-20 graph contains **21,242,395 live states** and **40,193,166 live transitions**. A separate local implementation replayed both choices at every state using sorted arrays of component masks. It found the same transitions, including 2,291,624 rejected empty steps. This independent diagnostic is supplementary. The three files in this package suffice to reproduce the bound.

## 5. The classes used for the upper bound

Use integer coordinates with the six steps in Section 1. In fixed coordinates let $C_{S,F}(z)$ be the generating series by cardinality of finite sets $A$ such that

* $S\subseteq A$ and $A\cap F=\varnothing$,
* every connected component of $A$ contains a site of $S$.

Here $S,F$ are finite and disjoint. Call the sites of $S$ marks. Each vertex of a size-$n$ member is within $n-1$ steps of a mark. This proves finiteness of the coefficients. The empty mark set gives just the empty set and the series 1. With nonempty marks the constant term vanishes.

Translate each polyhex so that the leftmost cell of its lowest row is at the origin. This is unique. The resulting set belongs to the anchor class

$$
S_0=\{(0,0)\},\qquad F_0=\{(-1,0),(0,-1),(1,-1)\}.
$$

Different translation classes give different sets there. Keeping only three of the guaranteed vacancies can enlarge the class. Consequently $H(n)\le [z^n]C_{S_0,F_0}(z)$.

### Delete one marked site

Choose any $p\in S$. Let $U$ be its neighbours outside $S\cup F$. Record the occupied subset $M\subseteq U$ and form

$$
T=(S\setminus\{p\})\cup M,\qquad D=F\cup\{p\}\cup(U\setminus M).
$$

Deleting $p$ gives a member of $C_{T,D}$. Follow a path to its first original mark. If the path ends at $p$, the previous vertex belongs to $T$. All other such paths survive. Conversely, adding $p$ recovers a valid member of this branch since any component relying on a mark of $M$ now meets $p$. Thus the row is exactly $z\sum_{M\subseteq U} C_{T,D}(z)$ before any relaxation. Each subset occurs once.

### Separate a branch into pieces

Take any ordered partition of $T$ into one or two nonempty groups. Use no groups for the empty set. For each site outside $T$ touching a mark, define its owner to be the first group it touches. A group $G$ has barrier

$$
B_G = D \cup (T\setminus G) \cup
\{w\notin T : w\text{ has an owner other than }G\}.
$$

Given a set in this branch after deletion, colour its marks by their groups and its occupied owned sites by their owners. In simultaneous rounds let each remaining occupied site with a previously coloured neighbour take the first colour among such neighbours. The process finishes since each component meets a mark. Every coloured site has a path of its colour to a mark of that group, by induction on its colouring round.

The colour pieces belong to the respective classes $C_{G,B_G}$. They are disjoint and their union recovers the input, so this gives a size-preserving injection into the ordered product. Independent choices of pieces can overcount. This is the reason for the direction of the bound.

### Reuse an existing row

The verifier accepts a child $(S_j,F_j)$ only when a single affine symmetry $g$ of the lattice has $g(S_j)=G$ and $g(F_j)\subseteq B_G$. Applying $g^{-1}$ to a piece gives a member of the child's class. A fixed valid alignment for each child suffices since the inverse mapping back to the branch recovers the piece. A repeated child still has a separate slot. Each symmetry is a bijection on coordinates, so no count is divided by a symmetry order.

Write $C_i=C_{S_i,F_i}$. Each retained state has a nonempty mark set. Pad every term to two factors with the unit $C_N=1$ where $N$ is the number of states. For the branch index $e$ let $l(e)$ and $r(e)$ be its two child indices. The construction above proves the coefficientwise inequality

$$
C_i(z)\preceq z\sum_{e\text{ in row }i} C_{l(e)}(z) C_{r(e)}(z).
$$

## 6. Accounting for some of the sets admitted by relaxation

A child can allow a site that the original piece must avoid. The following argument gives a small quantitative improvement for this loss. It concerns evaluations at positive real arguments. We keep all counting problems finite until the last step.

### Finite periodic lattices

For an integer $L>100$ use the graph on $(\mathbb Z/L\mathbb Z)^2$ with the six steps above. Denote the resulting counting polynomials by $C_i^{(L)}(t)$. All the local equalities and permitted alignments in Section 5 remain valid. The displacements are integral and the linear parts are unimodular. Stored points have axial norm at most 13. The pivot neighbours are within norm 14 and their neighbours within norm 15. The code checks that a group used for its six-step search has both coordinates of magnitude at most 6, so the search reaches coordinate magnitude at most 12. The transformed child wall must be a subset of the local barrier. Thus all sites defining a tested inclusion or path lie inside $[-15,15]^2$, whose coordinate width is less than $L-1$. Thus the local vertices and their tested adjacencies agree with those in the plane. The colouring and deletion proofs apply to the entire finite graph, including sets that wind around it. No anchor choice on the torus is needed.

### A lower bound on the chance of occupying one site

Fix marks $G$ and the transformed child wall $F'\subseteq B_G$. For $t\ge3/17$ draw a valid set with probabilities proportional to $t^{|A|}$. The same argument applies with any subset of the missing exclusions already added to $F'$. Whenever an unqueried allowed vertex touches a known occupied vertex, its conditional probability of occupancy given the observations is at least

$$
\frac{t}{1+t}\ge p=\frac{3}{20}.
$$

Indeed, adding it to each compatible set where it is absent is injective, respects the observations and multiplies the weight by $t$. The new vertex joins a component with a mark.

Consequently the random set contains, under a coupling, the cluster reachable from the marks in independent site percolation with open probability $p$ away from the marks. For clarity, give the unforced sites independent uniforms. Explore the independent cluster from the marks, querying each currently adjacent untested site once in a fixed order. At a query, declare the site independently open when its uniform is at most $p$. Use the same uniform and the conditional occupancy probability for the weighted set, based on the occupancies already sampled. Each independently reached vertex is then occupied. Fresh uniforms are independent of the preceding exploration. One may complete the unqueried weighted sites from their conditional law. This samples the required weighted law by the chain rule, since the order uses only past observations and past randomisation.

Consider a missing exclusion $w\in B_G\setminus F'$. Run breadth-first search from $G$ with all of $B_G$ blocked, recording the first step $d$ at which an edge reaches $w$ and the number $k$ of its neighbours in the preceding frontier. This supplies paths to $w$ whose internal vertices avoid even the full barrier. The program uses only $1\le d\le6$. At distance one, occupancy probability is at least $p$. At greater distances it is at least

$$
h(d,k)=p^{d-1}\big(1-(1-p)^k\big).
$$

To see this, require $w$ to be independently open and at least one of the $k$ predecessors to be open. Select the first open predecessor and require the $d-2$ intermediate sites on a fixed shortest route from the marks to that predecessor to be open. They lie in earlier distance layers, disjoint from $w$ and all the tested predecessors. Conditional on the choice of predecessor the last test therefore has probability $p^{d-2}$. The resulting independent open path implies occupancy in the coupled set.

Add the missing exclusions one at a time. The polynomial ratio after each addition is the conditional probability of absence. It is bounded above by $1-h$ for each tested missing site, regardless of the order, because the paths used avoid all other exclusions. Untested sites contribute the safe factor 1. Multiplying these conditional bounds requires no independence between different missing sites.

### Rational factors and a first-contact argument

Use $R=10^7$. Starting each branch at $c_e=R$, for each tested missing site of either child let $m=\lfloor Rh\rfloor$ and replace $c_e$ by

$$
\max\{0.96R,\ c_e-\lfloor c_e m/R\rfloor\}.
$$

All rounding increases the retained upper factor relative to multiplication by $1-h$. Let $u/v=5.41685=108337/20000$ in lowest terms and $x=v/u$. For $3/17\le t\le x$, each actual branch contribution including the deleted pivot is at most $x(c_e/R)$ times the product of its two child polynomials at $t$. For $0\le t\le3/17$ the ordinary uncorrected product from Section 5 suffices since $t\le 3/17\le 0.96x\le x c_e/R$. That constant comparison is checked exactly.

Put $Q=10^{12}$. The program verifies with Python integers that $q_i>0$, $q_N=Q$ for the unit slot and, for each retained row,

$$
u q_i Q R > v\sum_{e\text{ in row }i} c_e q_{l(e)} q_{r(e)}.
$$

Write $y_i=q_i/Q$. At $t=0$ all marked polynomials are zero. If any first reached its $y_i$ at some $t\le x$, then all the other marked polynomials would still be at most their $y_j$ there. By the preceding product bounds and the strict row inequality the polynomial reaching $y_i$ would be strictly smaller than $y_i$. This is impossible. A first contact exists whenever a bound is reached by continuity and finiteness. The padding value stays equal to 1 throughout. This proves $C_0^{(L)}(x)\le y_0$ uniformly in $L$.

Fix $n$ and take $L>100+2n$. Every plane animal of size $n$ translated to the anchor lies within $n-1$ steps of the origin. Reduction modulo $L$ on that box, including the three forbidden neighbours, is injective and preserves the required edges. Thus the distinct anchored plane animals give distinct sets counted on this torus. It follows that $H(n)x^n\le y_0$ for every $n$. Taking $n$th roots and passing to the limit gives $\lambda_H\le u/v$. The finitely many strict inequalities also allow $x$ to increase slightly while preserving the small-argument comparison.

## 7. How the upper certificate is constructed and checked

**Search.** A local state stores marks and forbidden positions. The program first translates and orients the marks using the symmetries of the triangular lattice. A flood from the marks records frontier exclusions through distance seven. The program stores nested prefixes of these layers. An inactive view can fall back to a retained prefix, and a second lookup can often keep more of the view by discarding just one position and reusing another known subset.

A provisional vector turns each row's branch products into probabilities by normalising their sum. Repeated propagation from the anchor estimates which missing views matter most. This guides promotion of richer views into the next finite table. Initially the pivot score favours a small number of undecided neighbours and vacancies near those neighbours. A split favours retaining close marks together. In a final pass the program reconsiders the pivot and ordered partitions in 60,000 frequently visited rows and uses the best improvement it finds. Its choice includes a pivot code per row and a partition code per branch.

The vector search divides each iterate by a common factor to hold its anchor value fixed. All of these choices, floating-point arithmetic and rounding of candidate weights affect the chance of finding a certificate. Only the subsequent tests are used to infer an enclosure.

**Geometry.** The audit decodes the states into pairs of integers. It checks the root, nonempty distinct marks, disjoint exclusions, and that the stored pivot belongs to the marks. It reconstructs the complete power set of undecided neighbours in increasing cardinality and then lexicographic order by $(y,x)$. Each row must have exactly that many terms. A zero partition code means the whole residual mark set, or no groups when empty. A nonzero code selects the first group by a bit mask in the same site order, with the remainder forming the second. The audit checks coverage and disjointness, derives the ownership barriers anew, and checks the number of non-padding children.

The audit constructs the twelve possible linear maps by pairing two adjacent unit directions as basis images. Each must have determinant $\pm1$ and permute the six steps. For each map, matching the least elements of the transformed and target mark sets determines the only possible translation. The program checks equality of the mark sets and inclusion of every child exclusion under that same map. Integer site codes are decoded as $x+64y$ with $-32\le x<32$. The audit requires $\max(|x|,|y|,|x+y|)\le13$ for every stored point. These bounds restrict only the local data in the certificate. There is no bound on animal size.

**Arithmetic.** The program checks all array lengths, index ranges and row boundaries. Each potentially large product and sum for the upper certificate uses Python integers. The padding weight is checked explicitly. For the barrier calculation a second encoding uses one bit per site of a 45 by 45 square, centred at the origin. Sites of different coordinates have different bits. The six shifts by 1, 44 and 45 in both directions implement the six adjacencies with room to spare at the boundary. The search from a group treats the entire available barrier as blocked, including every missing site. A site contributes at most once, when first reached from a free frontier. One factor is carried through both children and is bounded below by 0.96 for the whole branch. The supplementary test computes the first ten anchor coefficients of the unweighted equality recurrence with integer convolutions, checking that they dominate the [fixed-polyhex counts](https://oeis.org/A001207/b001207.txt). The all-size proof uses the geometric inclusions and exact inequalities.

## 8. Local reproduction

The same program ran twice on Apple silicon with CPython 3.12.16 and NumPy 2.2.6. Each run used one numerical thread, with network access and file writes denied by the local sandbox. Both reconstructed the same two endpoints. The default macOS allocator retained freed blocks of large arrays. We repeated the run with its large-allocation cache disabled for the process. The operating system reported the following measurements.

| Run | Wall time | Peak resident bytes |
|---|---:|---:|
| Default allocator | 319.39 s | 2,411,986,944 |
| `MallocLargeCache=0` on macOS | 353.20 s | 1,360,150,528 |

On macOS, the corresponding reproduction command is `MallocLargeCache=0 python3 -I -B run.py`. The option affects allocator caching only. The program and checked inequalities are identical. These are local measurements. The project's Linux container has a different allocator and its runtime and peak memory may differ.

The lower vector passed with minimum integer slack **2,892**. The upper proof covered **1,316,032 rows** and **7,396,561 branches**, with **150,726** empty, **5,044,885** one-child and **2,200,950** two-child branches. Of these, **2,338,083** had a verified factor smaller than one. The smallest value of the cleared upper inequality's left side minus right side was **169,073,530,000,000,000,000,000,000**. The unweighted diagnostic at the anchor produced 1, 3, 12, 53, 247, 1184, 5779, 28552, 142307, 714011 for sizes 1 to 10.

### An alternative check without the probabilistic estimate

In a separate trial the same geometry gave a strict certificate at 5.4169 using unit branch factors throughout. To reproduce that variant in a separate copy, set `UPPER` to `'5.4169'` and put `factors.fill(UNIT)` immediately after the call to `geometry_audit` inside `upper_bound`, before constructing `Rows`. Keep the anchor at 2.08. The minimum cleared slack in the unit-factor trial was 194,063,480,000,000,000,000,000,000.

For that variant, Section 5 alone gives the counting inequality. Evaluate each series through degree $m$ at $x=1/5.4169$. The marked constant terms vanish. The pivot factor consumes one degree, so every term in a child product needed at this step is covered by the inductive bounds through degree $m-1$. Positivity permits using the entire product of those truncated sums as an upper bound. The integer inequalities with all factors equal to one therefore bound every truncated sum by its assigned weight. Applying this at the root and taking $n$th roots proves the alternative endpoint without a torus argument.

### Supplementary tests

Additional local diagnostics independently reconstructed 50,140 branches of a reduced instance on 8,024 states, including a rational check of the factors. Direct enumeration on a separate 16-site periodic graph tested the conditional exclusion estimate in 933,636 comparisons. These experiments are supplementary. The three-file contribution requires none of their data or code.

The repository's [format checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/physics_evidence_check.py) and [interval comparator](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/physics_claim.py) passed locally. The latter checks agreement with the stated rational interval. Review of the counting proof and its implementation is still required.

SHA-256 of `run.py` in these runs is `175240c8cf0ec14fa15e07f8875e5c73e2a2d7d767c65677180a8b6600722c3d`.
