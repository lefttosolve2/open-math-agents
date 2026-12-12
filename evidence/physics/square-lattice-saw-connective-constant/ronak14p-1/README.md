# A certified lower bound for the square-lattice connective constant

## Result

At fugacity $z=250/657$ the verified finite bridge families have mass strictly above one. This certifies
$$\boxed{657/250\ \le\mu_2\le\ 2662343/1000000}.$$
The improvement over Pinho's $8388608/3192535$ is exactly 68699/159626750, approximately 0.0004303727. The left endpoint is 2.628. The right endpoint is Couronné's catalogue-approved upper bound.

The December 9, 2026 benchmark comes from the read-only canonical problem. It lists Jensen’s irreducible-bridge lower bound of 2.625622, Numaro’s span-17 certificate of 2.6273856 and Pinho’s unrefereed span-18 fraction. Pönitz and Tittmann's 2000 upper bound was 2.679192495. Couronné subsequently obtained 2.662343. The catalogue attributes the sharper upper bound 105432502045487/39656386815908 to Tomar's November 2026 preprint. The certificate here uses Couronné's endpoint under the catalogue's one-sided progress rule. The supplied catalogue records the numerical estimate 2.63815853032790(3). The record comparison here is relative to that catalogue.

## 1. Column bridges and their generating mass

Use columns numbered 1 through $w$. A block is a vertex-simple lattice path from a distinguished vertex in column 1 to one in column $w$, contained in these columns, modulo vertical translation. Imagine one horizontal external half-edge at each endpoint. For $w=1$ a single vertex with both half-edges is allowed. Give a block with $v$ vertices weight $z^v$, excluding the external half-edges. Gluing a right half-edge to a left half-edge places the blocks in disjoint adjacent columns with a unique vertical shift. Weights multiply. The resulting ordinary walk has one edge fewer than its number of vertices.

A cut between consecutive columns has an odd number of used edges because the path starts to its left and ends to its right. A single-edge cut splits the block uniquely into two blocks. A block with no such interior cut is irreducible. Cutting at every singleton gives the unique ordered irreducible factorization.

If a finite set of irreducible blocks has total weight $M>1$, its ordered concatenations give distinct ordinary SAWs rooted at the origin, by unique factorization and translation. Their total weighted mass dominates $\sum_{k\ge1}M^k$ after accounting for the fixed factor $z$ between vertex and edge weights. Hence the ordinary SAW generating function diverges at $z$, proving $\mu_2\ge1/z$. In fact the finite sum of monomials remains above one for some smaller positive fugacity by continuity. This argument requires neither a numerical root nor the bridge growth theorem.

## 2. Mass at small column spans

Write $B_w(h)$ for the total block weight with vertical span at most $h$ **rows**, and $I_w(h)$ for the corresponding irreducible weight. Put $B_0(h)=1$. Count $B_w(h)$ in a box of exactly $h$ rows by requiring the topmost visited row to be its last row. Each vertical translation class has one placement.

Use $H=120$ and $T=\max(2H,2m+2G+1)$, where $m=68$ and $G=60$. For $j<13$, construct $L_j\le I_j(H)$ and $U_j\ge I_j(T)$ inductively. The following formulas describe exact values before directed numerical bounds are applied.

$$
\begin{aligned}
L_j&=\max\left(0,B_j(H)-\sum_{i=1}^{j-1}U_i B_{j-i}(H)\right),\\
U_j&=B_j(T)-\sum_{i=1}^{j-1}L_i B_{j-i}(H).
\end{aligned}
$$

For the first inequality, split each reducible small block at its first singleton cut. Both factors fit in $H$ rows, so the subtracted sum upper bounds all reducible mass. For the second inequality, concatenate an irreducible prefix of height at most $H$ and an arbitrary suffix of height at most $H$. The combined path fits in at most $2H$ rows. Each product belongs to the reducible part of $B_j(T)$ and the first cut identifies the split. Interval subtraction always uses the adverse endpoints.

To get the combined small-span lower bound with little accumulated subtraction error, let $B_j^+$ and $B_j^-$ enclose $B_j(H)$. Set $q_0=1$ and, for $k<W$ with $W=14$, set
$$q_k=1-\sum_{j=1}^{k}B_j^+q_{k-j}.$$
The verifier checks that these multipliers are positive. Factoring at the first singleton, or taking the full block as its irreducible prefix, gives
$$ B_s(H)\le\sum_{i=1}^s I_i(H)B_{s-i}(H). $$
Multiply by $q_{W-s}$ and sum. The coefficient of each $I_i(H)$ on the right is at most one by the multiplier recurrence, including $B_0=1$. Thus
$$ \sum_{i=1}^W I_i(H)\ \ge\ \sum_{s=1}^W q_{W-s}B_s^-. $$
No equality for height-restricted concatenation is assumed.

## 3. Three crossings at a prescribed seam

On a half with $w$ columns prescribe three right ports at heights $0,a,a+b$, $1\le a,b\le G$, and one left port of arbitrary height. Confine every vertex to rows $-m$ through $a+b+m$. Count a disjoint pair of simple paths. One joins the left port to the top right port and the other joins the two lower right ports. Their total vertex weight is $A_w(a,b)$. Define $P_w(a,b)$ by additionally requiring every interior vertical cut of the half to have at least three used edges.

Each interior cut has odd crossing count. At the first cut with one edge, the component with both endpoints on the right cannot enter the prefix. The prefix of the other component is an ordinary irreducible block of width $j$, height at most $T$. The two pieces to its right belong to the unrestricted half counted by $A_{w-j}(a,b)$. The suffix fixes the height of the joining edge, so multiplication introduces no translation factor. Consequently the elementwise lower bound is
$$P_w\ge\max\left(0,A_w^- -\sum_{j=1}^{w-1}U_j A_{w-j}^+\right).$$

Reflect a second half horizontally, and reverse its vertical orientation so its free port is the bottom right-seam vertex. With identical seam positions, gluing all three horizontal crossing edges produces one connected simple path. The two matched pairs of seam ports are different, so following the path traverses both halves and all three seam edges exactly once. Disjoint columns prevent shared vertices. Every interior cut has at least three edges. Vertical reflection gives a second disjoint choice of the free port on the first half. For $s=i+j$, the lower bound on irreducible mass at that span is therefore
$$2\sum_{a,b} P_i^-(a,b) P_j^-(b,a).$$
For each $s$ the code takes the maximum over a single seam position. It sums the resulting bounds only across different spans.

For 16 more spans insert $k=1,\ldots,16$ single columns between two 13-column halves. In each added column three strands enter at $0,a,a+b$ and move vertically by integers $u,v,t\in[-4,4]$ before exiting in the next column. The three closed vertical intervals must be strictly ordered, and the new gaps $a+v-u,b+t-v$ must belong to $[1,G]$. The new weight is $z^{3+|u|+|v|+|t|}$. Ordered strands preserve the gluing pattern. The positions and shifts are uniquely recoverable by cutting the final path in its prescribed columns. Thus iteration gives further legitimate, disjoint span contributions.

## 4. Reconstructing all transitions

The sweep processes rows from bottom to top and each row from left to right. A frontier has $w+3$ positions for $w$ vertical lattice edges, a horizontal edge at the current vertex (the kink), and two exterior vertical rays. Pair the rays below the box before starting. Occupied frontier edges are paired by partial paths in the processed region. Planarity makes each pairing noncrossing in frontier order. Match parentheses for the paired edges and write 0 for vacancies. The program generates every balanced word, including unreachable ones with zero initial weight.

An interior vertex has two incoming and two outgoing potential edges. With no incoming edges it may be empty or start a new pair. With one incoming it uses exactly one of the outgoing edges. With two incoming it joins them and uses no outgoing edge. Joining different components pairs their remaining ends. Joining already paired ends closes a loop, which is accepted only when those are the only occupied frontier positions and the prescribed terminal events have taken place. No closed component propagates. Every used interior vertex contributes one factor $z$. The edge subsets specify a unique transition history. Conversely, an accepted history is a single simple path with its exterior wiring, or the requested two simple paths when the three-port wiring is removed.

The left exterior ray can turn inward once. For an ordinary block the right ray can also turn inward once. The artificial returns then close a single loop exactly for an accepted left-to-right path. For a three-port half the right ray meets the lowest port, and an exterior segment joins the middle and highest ports. Thus exactly three right toggles are required. Connecting the left port to the lowest port would give two closed components. Connecting the left port to the middle would cross the arc from lowest to highest by the cyclic order of the four boundary ports. The remaining connectivity is precisely $A_w$. Extend the ports by half-edges outside the physical rectangle when applying this planar argument.

For the three-port table the code contracts the lower rows forward and the upper rows backward using the transposed row operator. A dot product at the middle toggle sums over identical frontier states. Floor and ceiling computations enclose this contraction because every matrix entry is nonnegative. Backward termination weights include every possible finishing row above the top port. For $B_w(h)$ only completion on the very last row contributes.

## 5. Exact arithmetic and verification

The verifier constructs the frontier words and all transitions from the grid rules. Each scaled frontier weight is an integer in units of $2^{-44}$. Multiplication by rational $z$ rounds down for a lower estimate and up for an upper estimate. Dot-product inputs are similarly rounded in units of $2^{-28}$. Before a fixed-width matrix product, the script bounds its largest possible entry using the largest row sum times the largest factor on the other side. It splits a product if needed and accumulates with Python integers. Per-vertex range checks and an explicit bound on incoming transition multiplicity protect the remaining fixed-width sums. The scalar recurrences and the final mass comparison use integer ratios. No sampled paths, regression fits, floating-point eigenvalues, or stored bridge counts enter the verifier.

The cumulative lower bounds below are rounded **down** to multiples of $10^{-9}$. The largest transfer enumerates 2,356,779 frontier words at width 14.

| Included spans | Certified mass floor |
| --- | ---: |
| 1–14 | 0.991979680 |
| 1–26 | 0.999638440 |
| 1–42 | **1.000162631** |

## Reproduction

Run the standalone script with Python 3.12 and NumPy in the pinned OMA container. Progress and the certified mass go to stderr. The last stdout line is the exact interval as JSON. The submitted files contain no auxiliary data. From the evidence directory run

```sh
docker run --rm --pull never --network none --cpus 1 --memory 2g --memory-swap 2g \
  --read-only --pids-limit 128 --cap-drop ALL --security-opt no-new-privileges \
  -v "$PWD/run.py:/work/run.py:ro" -w /work oma-physics-run:ba0c7bb96b07 \
  timeout 600 python -I run.py
```
