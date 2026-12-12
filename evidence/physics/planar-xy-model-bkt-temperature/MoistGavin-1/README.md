# A lower temperature bound for the square XY model from zigzag paths

For the nearest-neighbour plane rotator on the square lattice, with unit coupling and the free exhaustion in the brief, I obtain

$$
 \frac{100000}{310747}\le T_c\le 1.1346 .
$$

The lower endpoint is approximately 0.32180519844. It improves on $400000/1251501$ in [jaykobdetar, PR 262656](https://github.com/lefttosolve2/open-math-agents/pull/262656) by about 0.002189. The upper endpoint is the classical one allowed in the [brief](https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature). PR 262656 also reports a substantially stronger upper bound. The exact transition temperature remains open.

This builds on the asymmetric split in [rpinho, PR 226161](https://github.com/lefttosolve2/open-math-agents/pull/226161), and on the zero-exit exploration and rank-one expansion of PR 262656. The new step is to keep short pieces of a zigzag path intact while summing the reflected heights. A cut can have an unfavorable sign when tested one site at a time. Summing adjacent sites jointly gives enough weight to higher amplitudes to compensate. The verifier here is new.

## Reduction to a trivalent height model

Put
$$
  X=1.15985,\qquad Y=1.94762,\qquad \beta=X+Y.
$$

Use the square-lattice construction in [van Engelenburg and Lis, Section 5, proof of Theorem 15](https://arxiv.org/pdf/2110.09465#page=15). For every square split the left and bottom bonds each into parallel bonds of strengths $X,Y$. Move the two $Y$ bonds to a copy of their common corner, initially tied to the original by an infinite coupling. Remove that tie. By the Ginibre inequality (their Lemma 16) this can only reduce spin correlations. The modified graph has the square grid with couplings $X$ and a subdivided NW–SE diagonal in every square with both couplings $Y$.

The dual integer height model has the following even edge weights, normalized at zero, where $I_n$ denotes the modified Bessel function.
$$
 W_j=I_{|j|}(X)/I_0(X),\qquad
 U_j=\big(I_{|j|}(Y)/I_0(Y)\big)^2.
$$
The two parallel dual edges crossing the subdivided diagonal have been combined by multiplying their weights. The resulting graph is trivalent. Each triangular face of the primal lattice gives one height vertex with two incident $W$ edges and one $U$ edge. These weights are strictly positive and log-concave in the integer index by the Bessel Turán inequality. They have summable tails of all polynomial orders by the Bessel series.

We use Theorem 3 and Corollary 10 of van Engelenburg and Lis. Absence of a translation-invariant Gibbs measure for this dual height model excludes exponential decay on the modified graph. Their Section 1 explicitly allows nonhomogeneous couplings. Here the assignment is periodic with just two positive strengths. In the current expansion each occurrence of a bond carries its own coupling, and switching preserves the total multiplicity on each bond. Bounds on local multiplicities can be taken uniformly over these two strengths. The dual collapse is precisely the one in their proof for the square lattice. An exponential bound on the original lattice would imply one on the modified graph, including for the new vertices. For those, restore ties to their original corners by monotonicity, changing distances by at most a constant in projected coordinates. These comparisons hold first in finite volumes with free boundary and pass to exhaustion. Consequently it suffices to exclude an invariant height Gibbs law at the displayed strengths. Exponential decay at any larger inverse temperature would imply decay here by monotonicity as well.

## Exploration and reduction of the boundary data

Suppose such a law exists and choose a translation-ergodic Gibbs component. Use [Lammers, Sections 3 and 5](https://arxiv.org/pdf/2012.09687#page=5) through the planar noncoexistence step of Lemma 5.8. We detail which parts apply because $U_1$ is **below** $1/2$.

* Theorem 5.1 and Corollaries 5.2–5.3 give integrability of heights and positive association. Lemma 5.7 gives an integer mean at a chosen root $o$. Subtract this integer so the root mean is zero. These steps use convex even potentials and translation invariance. Section 3 explicitly separates this part from the excitation hypothesis, and the end of Section 2 discusses periodic edge-dependent potentials.
* Mark each edge by the sign of the sum of its endpoint heights, with independent fair signs on ties. These signs are increasing in the heights and tie variables. They are positively associated and ergodic. As in the first part of Lemma 5.8, each sign has at most one infinite cluster by the Burton–Keane argument. Finite changes giving either sign on all edges incident to a finite set are possible since every integer height has positive local weight. Planarity of the line graph follows from trivalence. The planar noncoexistence result used in that lemma thus rules out simultaneous percolation of both signs. This part precedes the use of the excitation condition. Reverse all heights and signs if necessary so negative edges do not percolate.

In a large finite ball reveal the exterior heights. Starting at all nonpositive exterior neighbours, explore through nonpositive vertices, crossing a zero-zero edge only if its tie sign is negative. Every step uses a negative edge. Condition on the reached set and its heights, leaving the coins on its boundary unobserved except for the requirement that the exploration stopped. With probability tending to one, the ball of graph radius six around $o$ is inside the original ball and untouched. Indeed otherwise a negative path would stretch from a fixed finite set to arbitrarily large distances, impossible almost surely by local finiteness and nonpercolation.

For a fixed reached set, the condition of being reachable within it uses only its internal coins and those on its entry edges. The remaining condition is failure at every exit, independently given all heights. Thus in the unreached region the original interior weights remain in force. An edge of weight $w=W$ or $U$ entering an unreached height $t$ contributes as follows.

* From a reached negative height $a$, the factor is $w_{t-a}{\bf1}_{t\ge1}$.
* From a reached zero the factor is $C_w(t)=w_t{\bf1}_{t\ge1}+\frac12{\bf1}_{t=0}$.
* From a positive exterior height $a$, the factor is $w_{t-a}$.

Condition further on all unreached sites adjacent to reached negative heights. Each has height at least one. Remove them from the domain and consider the component containing the root, on the untouched event above. For a lower bound on its root mean we can lower every positive boundary height, including these removed sites, to one. Indeed increasing a fixed boundary height gives an increasing likelihood ratio on the adjacent height by log-concavity. The finite-volume measure is positively associated by the FKG lattice condition, since each interior edge is log-supermodular and the remaining boundary factors are one-site terms. One can first restrict to a finite height interval and pass to the limit. Thus only two boundary types remain, $C_w$ and $S_w(t)=w_{t-1}$. The root and all vertices within distance three of it have no boundary factors.

We prove that the root mean with these reduced boundary data is at least $1/2$. The argument is finite-volume and all sums can first be cut off symmetrically about $1/2$, keeping heights $-M,\ldots,M+1$ for $M\ge2$. Removing the cutoff is legitimate. A spanning tree from a fixed boundary value bounds the unrestricted sums and first moments by products of summable weight tails, since all other weights are at most one.

## Sign expansion and path decomposition

Write each height as $t=1/2+s(m+1/2)$ with $m=0,1,\ldots$ and $s=\pm1$. For an interior edge of weight $w$ the factor is
$$
 \tfrac12\big(F_+(m,n)+s_i s_j F_-(m,n)\big),\qquad
 F_\pm(m,n)=w_{m-n}\pm w_{m+n+1}.
$$
Both kernels are nonnegative. For either kernel $F$ put $f(m)=F(m,0)/F(0,0)$. Use
$$
 F(m,n)=F(0,0)f(m)f(n)+R(m,n).
$$
Here $R\ge0$ and it vanishes if either amplitude is zero. To check this, let $r=w_1$ and $m\ge n\ge1$. Log-concavity gives $w_{m-n}\ge w_m/w_n$, $w_n\le r$ and $w_{m+n+1}\le r^3 w_{m-n}$. The product term is at most $(1+r)w_m w_n$ for the plus sign and $w_m w_n/(1-r)$ for the minus sign. The verifier checks $(1+r)r^2<1$ and $r^2<(1-r)(1-r^3)$ for both weights.

The $W$ edges form disjoint doubly infinite zigzags on the full graph. In square coordinates the lower triangle of a square joins the upper triangles in its neighbours to the left and below. Following two successive $W$ edges translates by $(1,-1)$ or its negative. In the finite component these zigzags become paths, including possibly isolated vertices. Each path has a vertex with an interior $U$ edge. Otherwise it would constitute the entire connected component, inconsistent with the interior $U$ edge at the root.

Partition every even path (counting vertices) into adjacent pairs. On an odd path number the vertices from 1 and select a vertex with interior $U$ edge. At odd index leave this vertex as a singleton. At even index form a triple with its two neighbours. Either choice leaves two even paths to pair off. A singleton and the middle of any triple thus have an interior $U$ edge.

In the numerator for the mean of $t_o-1/2$, apply both expansions above to **all** interior $U$ edges and to $W$ edges between blocks. Leave the $W$ edges inside a pair or triple unexpanded for now. In each term selecting an $R$, fix the amplitudes at both ends, equivalently expanding $R$ into individual matrix entries. Their amplitudes are at least one. The other selected terms give one-site factors $f_+(m)$ or $s f_-(m)$ up to positive constants. After these choices the remaining sums factor over blocks.

For clarity, when internal edges are expanded in signs, the sign sum at a site takes one of two forms. With $P(t)$ the product of its actual boundary factors it uses
$$
 P(m+1)+P(-m)\quad\text{or}\quad P(m+1)-P(-m)
$$
according to even or odd incident minus parity. The root insertion reverses parity there and multiplies by $m+1/2$. Any fixed amplitude $m\ge1$ gives a nonnegative result for either parity because $C_w(-m)=0$ and $S_w(m+1)\ge S_w(-m)$. Every block with no boundary factors also has nonnegative sum, including the root block. At a singleton the two possible boundary edges are of type $W$, and $W_1>1/2$ covers their difference even at $m=0$.

## Joint sums on pairs and triples

Split each remaining free amplitude into the low range $0\le m\le2$ and individual fixed values $m\ge3$. We show the block sum is nonnegative for each resulting choice. If all sites of the block are free and low, sum jointly using the original $W$ edges within the block.

Specifically, use the four possible exterior factors on an edge of type $w$,
$$
  C_w(t),\quad S_w(t),\quad f_+(m),\quad s f_-(m).
$$
Write $A_i(t)$ for the selected $U$ factor at position $i$ and $L(t),D(t)$ for the outer $W$ factors at the two ends. For a block of size $d=2,3$ the test is
$$
 \sum_{t_1,\ldots,t_d=-2}^{3}
 L(t_1)D(t_d)\prod_{i=1}^d A_i(t_i)
 \prod_{i=1}^{d-1} W_{t_i-t_{i+1}}\ge0.
$$
The middle factor $A_2$ of a triple is restricted to the two interior choices. Blocks with no boundary factors are already covered by sign expansion. This leaves $4^4-2^4=240$ pair tests and $2(4^4-2^4)=480$ triple tests. All sums exceed $10^{-6}$.

The need to sum jointly can be seen at an endpoint with $C_W,C_U$ and a single externalized minus factor from a $W$ edge. Its amplitude-zero difference is $W_1 U_1-1/4<0$. The joint test includes the positive terms associated to nonzero amplitudes of the neighbouring site.

### Fixed amplitudes and the entire tail

We now justify reducing the unbounded heights to the finite tests. At a free end of a block next to a fixed amplitude $n\ge1$, expand their joining $W$ edge in signs. For either sign, log-concavity gives
$$
 \frac{F_\pm(1,n)}{F_\pm(0,n)}
 \ge \frac{1-W_3}{W_1+W_2}>\frac32.
$$
Indeed $W_{n+2}/W_{n-1}\le W_3$, $W_n/W_{n-1}\le W_1$ and $W_{n+1}/W_{n-1}\le W_2$.

At the free end only odd parity at amplitude zero can give trouble. A negative difference there requires the $U$ factor $C_U$. A positive-height outer $W$ boundary $S_W$ rules it out since $U_1>W_1/2$. Otherwise let $g(t)$ be the magnitude of the outer $W$ factor, one of $C_W,f_+,f_-$. The verifier checks in each of the three cases that
$$
  \tfrac32 U_2 g(2) > \tfrac12 g(0)-U_1g(1).
$$
After division by $F_\pm(0,n)$ the left side bounds the amplitude-one contribution from below. This offsets the entire possible deficit. All later amplitudes have nonnegative sign sums.

Here is how these checks exhaust the cases with fixed amplitudes, whether fixed by an $R$ entry or by the high range.

* In a pair, expand the internal edge in signs. Each site is fixed or is a free end next to a fixed site.
* In a triple with fixed middle, expand both internal edges in signs and apply the same argument at both ends. If both ends are fixed, the middle has no boundary factors and is harmless for both parities.
* In a triple with just one fixed end, expand the incident edge in signs. For its kernel $F(n,m)$, with $m$ the middle amplitude, apply the product-plus-remainder expansion. The product supplies an outer factor $f_\pm(m)$ with its corresponding sign choice to the remaining low pair, covered by the joint tests. A remainder fixes $m\ge1$, reducing to the fixed-middle case.

This proves the required nonnegative numerator. The proof treats arbitrarily large heights analytically. Only the low blocks need direct enumeration.

## From the local tests to the endpoints

Conditional on the exploration, on the untouched event the mean at the root is at least $1/2$ by the boundary comparison and the block argument. The event has probability tending to one. By integrability, the contribution of the complement to the unconditional root mean tends to zero. This contradicts the assumed zero mean. Thus there is no invariant height Gibbs law, proving $T_c\ge1/(X+Y)$.

For the classical upper endpoint, [Aizenman and Simon](https://collaborate.princeton.edu/en/publications/a-comparison-of-plane-rotor-and-ising-models/) compare the plane-rotator correlation at inverse temperature $\beta$ with the Ising correlation at $\beta/2$. Using the square Ising critical point gives $\beta_c\ge\log(1+\sqrt2)$. The verifier bounds this logarithm below by twelve positive terms of $2\operatorname{atanh}(z)$ at $z=0.41421356<\sqrt2-1$.

## Arithmetic

Run the program with Python 3.12 and the standard library. It bounds $I_n(x)$ by summing its positive series through index 18. The upper remainder is the first omitted term divided by one minus the ratio from index 19 to 20, since later ratios decrease. Normalization and the rank-one factors are bounded using rational intervals. For the 720 sums, the verifier rounds each nonnegative magnitude outwards at denominator $10^{18}$. It multiplies lower endpoints on positive terms and upper endpoints on negative terms with arbitrary-precision integers. The common denominator for a block of $d$ sites is $(10^{18})^{2d+1}$. The smallest resulting lower bound rounded down to billionths is 1,080 billionths. Floating-point tests with SciPy were used only to choose the strengths.
