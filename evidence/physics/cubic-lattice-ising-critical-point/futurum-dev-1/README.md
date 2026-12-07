# A lower bound for the critical coupling of the simple cubic Ising ferromagnet

**Theorem.** For spins $\pm1$ on $\mathbb Z^3$, nearest-neighbour energy $-\sum_{\{x,y\}}\sigma_x\sigma_y$ counting each unoriented bond once, zero magnetic field, and $K_c=\inf\{K>0:m^+(K)>0\}$ defined by the plus-boundary box limit,
$$
\boxed{\quad 0.2166910470 < K_c < 0.2528.\quad}
$$

Run `python3.12 -B run.py` from this folder. Python and NumPy suffice. The program runs offline on one computation thread, uses anonymous memory, recomputes its local integral table and its entire positive vector, and prints the contents of `claim.json` on its last line. It raises an exception on a failed certificate check. The final single-process run on arm64 macOS with CPython 3.12.8 took **169.783 seconds wall time** and 169.37 seconds of CPU time. Peak RSS was **1,470,529,536 bytes** (1.471 GB). Its last stdout line matched `claim.json` byte for byte. A re-run of this revision in the project's Docker sandbox on the same host took **227 seconds** (about 1.35× native). Timing on a slower public runner has not been measured.

The lower bound uses the selected-path expansion and local allocation of Zhongpu Qiu, *Upper and Lower Bounds for the Critical Point of the Three-Dimensional Ising Model*, arXiv:2611.31872v1, §§2–5. The argument is given below. The changes are the reference coupling, the allocation, and a joint contact and shape operator at memory 18. The prism verifier uses exact spin sums on two halves of a prism. The global verifier moves the shape factor onto the witness so it can reuse an integer, unweighted row evaluation. No numerical certificate from Qiu is an input. The upper bound is the classical Fröhlich–Simon–Spencer infrared bound, $K_c\le W/6<0.2528$, with $W$ Watson's simple cubic integral. We cite this one-sided bound, including its numerical evaluation.

## From spin correlations to paths

Let $T_L=(\mathbb Z/L\mathbb Z)^3$ for even $L\ge8$, with periodic bonds $E_L$. On any finite graph and for edge weights $a_f=\tanh K_f$, write $E(a)$ for the sum of $\prod_{f\in A}a_f$ over even edge sets $A$, and $O_{vw}(a)$ for the same sum over sets odd just at $v,w$. Expanding $\prod_f(1+a_f\sigma_i\sigma_j)$ and summing the spins gives $G(v,w)=O_{vw}/E$ for $v\ne w$. The factors $\cosh K_f$ cancel. Put $u=\tanh K$.

In an edge set odd just at $x,y$, both odd sites belong to the same component by parity. Select a shortest path between them in this set, breaking ties by any fixed order. Its vertices are distinct. Let $D(P)$ consist of **all** bonds of the torus spanned by these vertices, and call the $c(P)=|D(P)|-|P|$ non-path bonds chords. A selected path cannot have a chord present in the edge set, since that chord would shorten it. Removing the selected path leaves an even set outside $D(P)$. The path and remainder determine the original set. Summing over all such remainders gives
$$
 G_L(x,y)\le \sum_{P:x\to y}u^{|P|}e^{-I(P,u)},\qquad
 I(P,u)=\log\frac{E(u)}{E(u\mathbf1_{E_L\setminus D(P)})}.
$$
The sum on the right includes all vertex-simple paths, including paths winding around the torus.

Set all weights in $D(P)$ to $s$, keeping all others at $u$. For $e=vw\in D(P)$ let $C_e(s)$ be the correlation across its endpoints after deleting $e$. Splitting even sets according to membership of $e$ gives $E=E_{-e}+sO_{vw,-e}$. Its partial log derivative in the weight of $e$ is $C_e/(1+sC_e)$. Varying all induced bonds together and integrating gives
$$
 I(P,u)=\sum_{e\in D(P)}\int_0^u\frac{C_e(s)}{1+sC_e(s)}\,ds .
$$
We use Griffiths–Kelly–Sherman positivity and monotonicity of correlations for nonnegative couplings. Deleting other bonds and lowering their weights lowers $C_e$. The displayed integrand is nonnegative and increasing as a function of $C_e$. Each term can therefore be bounded on its own subgraph, even when those subgraphs overlap.

## The 28-site calculation

Use axial coordinate $t$ along $e$, with its hubs at $(0,0,0)$ and $(1,0,0)$. At $t=0,1$ take the squares $|y|,|z|\le1$ and at $t=-1,2$ the crosses $|y|+|z|\le1$. Take all induced edges except $e$, giving 50. For $L\ge8$ these coordinates embed with exactly the indicated adjacencies. At each hub, the four transverse neighbours and its opposite axial neighbour have marks recording membership in $P$. Two five-bit masks describe the ten marked positions, with the transverse bits in opposite pairs and the axial bit last. Both hubs and all 16 remaining sites get mark one. Thus the marks dominate the indicators of path membership.

Fix $u_0=0.21336$. On $0\le s\le u_0$ use weight $s$ between marked sites and $u_0$ elsewhere. Every induced bond in the prism has both sites marked. Other physical weights outside $D(P)$ are $u\ge u_0$. These assignments give the local comparison above. Write $E_h(s),N_h(s)$ for the prism's even and two-source polynomials with this assignment. Then $I(P,u)\ge\sum_e\ell_{h(e)}$, where a valid $\ell_h$ is any lower bound on
$$
 \int_0^{u_0}\frac{N_h(s)}{E_h(s)+sN_h(s)}\,ds .
$$
On $[u_0,u]$ the original correlation integrand $C_e(s)/(1+sC_e(s))$ is nonnegative, so we discard that part of the integral. For a fixed pattern $h$, the local integral and its certified lower bound $\ell_h$ depend only on $u_0$. The same table therefore applies at every $u\ge u_0$.

**Panel lemma.** For $0\le a<b\le u_0$,
$$
 \int_a^b\frac{N_h(s)}{E_h(s)+sN_h(s)}\,ds
 \ \ge\ (b-a)\frac{N_h((a+b)/2)}{E_h(b)+bN_h(b)}.
$$
The polynomials have nonnegative coefficients, so $E_h(s)+sN_h(s)\le E_h(b)+bN_h(b)$ throughout the panel.  
The numerator is convex, so its integral over the panel is at least $(b-a)N_h((a+b)/2)$ by Jensen's inequality.

We divide into 64 equal panels and sum the integer floors of $10^{12}(b-a)N_h((a+b)/2)/(E_h(b)+bN_h(b))$. Dividing the result by $10^{12}$ gives the certified table. For example the lower numerators in units of $10^{-12}$ are 10952400566 for the two axial bits alone and 2749409377 for the fully marked pattern. The code constructs all square symmetries and exchanges of hubs on masks. They preserve the marked graph and give 123 representatives for all 1024 cases.

**Exact evaluation.** Cut the eight bonds joining the two central squares. Each half has 14 vertices and 21 bonds. At all evaluation points write $s=S/q$, $u_0=U/q$ with the same $q=128\,\mathrm{den}(u_0)$. In one half fix the hub spin positive. For each of the 256 spin configurations on the eight bridge sites, sum over the 32 end-cross configurations. Each term is a product of integer factors $q\pm S,q\pm U$, with the minus sign for a disagreement. The code groups the 32 terms by their two disagreement counts. For each bridge subset $B$, form the signed half sum $H(B)$ by inserting the product of its site spins. The eight successive sums and differences in `half_transforms` compute all these character sums by expanding that product. The right half uses independent spins measured relative to its own hub.

Expand the eight bridge factors. A subset $B$ contributes the product of its left and right $H(B)$, multiplied by $S^i U^j q^{8-i-j}$ when it has $i$ selected marked-marked bonds and $j$ other selected bonds. A reversal of the right hub spin inserts $(-1)^{|B|}$. Summing over both signs of each hub therefore selects even $|B|$ for the ordinary partition sum and odd $|B|$ with a two-hub spin insertion. The resulting sums equal $E_h,N_h$ multiplied by the **same constant** $2^{26}q^{50}$, independent of $S$ and the pattern. This last independence is needed when comparing a midpoint numerator with a right-end denominator. All powers, transforms, sums, products and panel divisions use Python integers, including the NumPy object arrays. The bounded native histograms count at most 32 spin configurations per cell.

## Charging bonds to vertices

In units of $10^{-12}$ the path and chord charge arrays indexed from zero are
~~~
P = [0,4215222181,2714690300,1316371644,0,4215222181,2714690300,1434022110,743199235,0]
C = [0,0,3001063752,2781200060,1819215790,0,3001063752,2898850527,2562415036,2107611085]
w = [1133354345,546788397,546788397,95511152,0]
theta = 1465812915
gamma = 8430444182
~~~
Write $P_t,C_t,w_\tau,\theta,\gamma$ for the displayed integers divided by $10^{12}$. For a five-bit hub mask $a$ let $J(a)$ count its four transverse bits, let $o(a)$ be its opposite-axial bit, and put $t(a)=J(a)+5o(a)$. Write $|a|=J(a)+o(a)$. Orient the middle bond in direction $\delta$ from the left hub to the right. The outer directions $d,e$ point from the respective hubs toward the preceding and following path sites. The two axial possibilities are $d=-\delta$ and $e=\delta$. Define $\tau(d,e)=S$ if both are axial and $A$ if exactly one is axial. When both are transverse, $\tau=U$ for $d=e$, $T$ for $d\perp e$, and $Z$ for $d=-e$. The vector $w$ has order $(S,A,U,T,Z)$.

The allocation was chosen by a floating-point linear programming search with objective $\gamma+0.049w_S+0.352w_A+0.100w_U+0.320w_T+0.179w_Z-0.19\theta$. Only the integer witness enters the proof. The three conditions are as follows.

1. **Path bonds (A1).** For every mask pair $h=(a,b)$, every occupied specified direction $d$ at its left hub and every occupied specified direction $e$ at its right hub,
   $P_{t(a)}+P_{t(b)}+w_{\tau(d,e)}\le\ell_h$. The program enumerates both directions and checks the integer inequality on lines 529–537. [run.py](run.py#L529)
2. **Chords (A2).** For every $h=(a,b)$ with $|a|\ge2$ and $|b|\ge2$,
   $C_{t(a)}+C_{t(b)}\le\ell_h+\theta$. Lines 538–539 check this condition. Lines 540–553 independently regroup and verify both bond conditions. [run.py](run.py#L538)
3. **Vertices (A3).** For every $S\subseteq\{\pm e_1,\pm e_2,\pm e_3\}$ and every two-element set $B\subseteq S$ of path directions, define $t(d,S)=\#\{e\in S:e\perp d\}+5\mathbf1_{-d\in S}$. Then $\sum_{d\in B}P_{t(d,S)}+\sum_{d\in S\setminus B}C_{t(d,S)}\ge\gamma$. Lines 555–564 enumerate all subsets and pairs, and lines 565–570 check the 12 grouped cases and charge nonnegativity. [run.py](run.py#L555)

Exclude the endpoints of $P$ and every path vertex neighbouring either endpoint. At most 14 vertices are excluded. Every induced bond incident to a remaining vertex has two interior ends. On a path bond with two interior ends, the two actual outer sites supply a choice in condition 1. On a chord with two interior ends each hub has two incident path bonds distinct from the chord, so condition 2 applies. Sum these inequalities over bonds with two interior ends. Keep every triple charge and the half-edge charges at the remaining vertices. Nonnegativity allows all the other charges to be dropped. Condition 3 applies at every remaining vertex, yielding for $n=|P|$
$$
 I(P,u)+\theta c(P)\ge\gamma(n-13)_++\sum_{i=1}^{n-2}w_{\tau_i}.
$$

## The joint transfer inequality

Lift a torus path from a fixed root to $\mathbb Z^3$ using its physical step directions. Store a suffix of the lift up to translation and signed coordinate permutations. The empty word is the start (one vertex). Refuse a move onto any stored vertex. After an accepted move append it and keep the longest suffix whose length $a$ and end-to-end Manhattan distance $d$ satisfy $a+d\le18$. Since $a$ and $d$ have the same parity, memory 17 has exactly the same eligibility test as 16. Deleting a step from either end preserves eligibility. Appending cannot make an ineligible starting point eligible. The state is always a suffix of the true walk in physical coordinates, and every refusal projects to a visited torus vertex. Thus the set $B$ of physical directions to unvisited torus sites is contained in the state's available set $A(s)$. For paths of length at least three the entire last triple is retained, since $3+3\le18$.

For a nonempty state set $j(s)=5-|A(s)|$. For a true path at time $i\ge1$ let $a_i$ count the tip's neighbours among earlier sites other than its predecessor. Then $a_i=5-|B_i|$, and $\sum_{i=1}^n a_i=c(P)$ because each chord has a unique later endpoint. This reasoning uses the true torus for $B_i$, including any contacts lost on lifting or forgetting. Set $j(s_0)=0$. Define
$$
 o(s)=1-w_\tau+w_\tau^2/2,\quad
 \kappa=(1-\theta)^{-1},\quad
 D(s)=10^{-7}\lceil10^7o(s)\kappa^{j(s)}\rceil .
$$
Use $o=1$ if the state has fewer than three steps. Otherwise $\tau$ is its *ending* triple. Taylor's theorem and $0<\theta<1$ give $o(s)\ge e^{-w_\tau}>0$ and $\kappa\ge e^\theta$.

Let $H$ be the unweighted adjacency matrix counting each physical label with its multiplicity. The fixed cap is $\Lambda=47265500/10^7=4.7265500$. The largest row quotient rounded upward to the same grid was 4.7265326, leaving a margin of 0.0000174. The last pass certifies a positive integer vector $y$ with
$$
 D(s)(Hy)(s)\le\Lambda y(s)\qquad\text{for every }s .
$$
The physical witness is $v(s)=y(s)/o(s)$. On moving to state $t$, the new shape factor $o(t)$ times $v(t)$ equals $y(t)$. The displayed diagonal inequality therefore bounds the full-set row $\kappa^{j(s)}\sum_{d\in A(s)}o(s_d)v(s_d)$ by $\Lambda v(s)$, including the start with its separate six-label convention.

**Taking a subset.** Every summand $y(s_d)$ is at least $\min y$. The verifier checks $\min y\ge\theta\max_s(Hy)(s)$ across the entire graph. In deleting one label from any current subset sum $S$, one removes at least $\theta S$, so multiplying the new sum by an additional $\kappa$ gives at most the old sum. Repeated deletion proves the required bound for every $B\subseteq A(s)$ in each noninitial row. The measured integer extrema are $\min y=2000$ and $\max Hy=1020792$. The exact check is $2000\cdot10^{12}\ge1465812915\cdot1020792$. This establishes attainment of the full-set maximum on the particular witness used in the proof, including trapped states and labels with repeated successors.

For any prefix, the sum over its legal next steps of $\kappa^{a_i}o(s_{i+1})v(s_{i+1})$ is thus at most $\Lambda v(s_i)$, setting $a_0=0$. Iterate by induction over extensions, starting with the empty prefix. Dropping the final $v$ costs at most $1/\min v$. The factors paid before each move omit the last tip's $a_n\le5$, which costs at most $\kappa^5$. Consequently
$$
 \sum_{P:\,|P|=n} e^{\theta c(P)}\exp\!\left(-\sum_i w_{\tau_i}\right)
 \le \kappa^5\frac{v(s_0)}{\min v}\Lambda^n .
$$
All constants are independent of $L$.

## Generating and verifying the 229,530,081 rows

Canonicalise the chronological step word by naming axes in order of first use with their first occurrence positive. Every eligible self-avoiding word is reachable, since its prefixes are eligible. The trie has these canonical words as nodes and retains a child only when the whole extension is eligible and self-avoiding. A step on a used axis has multiplicity one. The first step on an unused axis has multiplicity twice the number of unused axes.

Write $Fs$ for the canonical word obtained by deleting the oldest step. To generate the children of $s$, compare trial directions in the coordinate frame of $Fs$. The child mask of $Fs$ tests all vertices of the suffix except the oldest vertex of $s$, and the displacement explicitly tests that vertex. A retained extension must also satisfy the length-distance bound. These tests are sufficient, and the suffix-child mask is necessary by substring closure. At age one the mask of the empty word represents its one canonical child. The generator keeps a frame among the 48 signed permutations. When a direction is new to the suffix it renames that axis to the next available positive axis and composes the frame with that renaming. Deleting the first step removes its axis precisely when that axis was used only once. This explains the `MAPPED` and `FRAME` tables and the axis counts in `Graph`.

**Row evaluation.** For an arbitrary integer vector $x$, compare physical moves from $s$ and $Fs$ in the same frame. Moves blocked by $Fs$ are blocked by $s$. A move hitting the oldest vertex is legal from $Fs$, and there is at most one such physical direction. Its successor $u_s$ is the full extension of $Fs$ since it has length $|s|$, end distance one and $|s|+1\le18$. If the extension from $s$ is a trie child $t$, the corresponding extension from $Fs$ is $Ft$. In all other allowed moves the oldest vertex is discarded and the two successors coincide. Hence
$$
 (Hx)(s)=(Hx)(Fs)+
 \sum_{t\text{ child of }s}m(s,t)[x(t)-x(Ft)]
 -\mathbf1_{\rm close}(s)x(u_s).
$$
At the root use $6x(+x)$. In particular a close subtracts **one** label. Child differences include the full physical multiplicity even when deleting a step changes the canonical frame. This identity explains how the verifier can apply a joint weighted transfer bound with no signed rounding in a row.

Children are consecutively numbered. A child of $Fs$ is addressed by a first-child offset and a three-bit rank. Closing ranks are stored with an offset of one to distinguish absence. First-child offsets are sampled every 32 rows, with local byte offsets. At large depths the code reconstructs $Ft$ as a child of $Fs$ for batches of descendants. The even levels have no close by parity. At age 17 all endpoints are adjacent to the oldest vertex. At age 16 the distance is two and there are at most two moves that reduce it to one. This allows four-bit rank codes and packed terminal directories. The constructor checks all layer sizes and the packing bounds. At ages up to three the shape and contact count are computed by explicit coordinates. At higher ages the ending triple is the same in $s$ and $Fs$. The count of blocked directions increases only for the move hitting the oldest vertex. Thus the diagonal index is inherited from $Fs$ with a unit increment for that move. This also recovers the terminal diagonal without storing another full layer.

**Witness search.** The suffix-difference relaxation from the supplied unweighted memory-18 program seeds a 16-bit vector. It estimates $y(Fs)-y(s)$ from closing terms and child differences from deep to shallow and integrates them back from shallow to deep. The warm start saves the leaf gaps computed in the upward sweep for use in the downward sweep and releases its buffers before constructing the joint tags. It makes 12, 4, 2 and 5 sweeps through maximum ages 12, 14, 16 and 17 respectively. The search uses six weighted power steps in 16-bit integers with a floor of 500. It then uses 3 steps at four times the resolution, with a floor of 2000. Each fine weight occupies one 16-bit word and two high bits, with four high-bit fields per byte. Each row difference reads old weights only at its own age and the next age. Once a whole layer has been summed, its old weights can be released. Its exact row sums supply the following layer before being converted to new weights. The penultimate layer stores its row sums in a 16-bit low word and an eight-bit high word, checking each sum is below $2^{21}$. The terminal layer packs the updated weights directly. In verification the arrays are read-only, and a completed layer is released after its last use. In the tuning run, the maximum row quotients rounded upward after eight, nine and ten weighted steps were 4.7266001, 4.7265326 and 4.7264898. Nine steps suffice for the fixed cap and keep the reference weight admissible. All search parameters are heuristic. The proof uses solely the final read-only evaluation on that integer vector. A bound on a limiting spectral radius, convergence of iteration, or an extrapolation in the memory size is unnecessary.

**Numerical ranges.** An eligible word has $d\le\min(a,18-a)\le9$. Coordinates during construction have absolute value at most ten, axis counts are at most 17, and all packed coordinates and frames fit their fields. Layer indices fit 32 unsigned bits and a local offset is at most $31\cdot6$. Generated terminal offsets and rank codes are range-checked. Warm-start gaps and weights use 16 bits. Child multiplicities sum to at most six. Seven terms of size 65535 fit a signed 32-bit accumulator. The warm-start quotient uses 64-bit integers for the combined sum. The final encoding enforces $2000\le y<2^{18}$. A row is bounded by $6\cdot2^{18}$ and a correction by $7\cdot2^{18}$, both below $2^{31}$. Prefix sums of child differences use signed 64-bit integers, since even $6\cdot229530081\cdot2^{18}<2^{63}$. The verification multiplies the exact integer row sum by $10^7D(s)$, adds $y(s)-1$ and divides by $y(s)$ to round its quotient upward on the $10^{-7}$ grid. The diagonal numerators are below $11\cdot10^6$ even for the unused table entries. All row-quotient products are below $2^{45}$. At the one fourfold rescaling the input weights are at most 65535, so even $4\cdot 11\cdot10^6\cdot6\cdot65535<2^{45}$. Powers of rational prices and all endpoint arithmetic use Python arbitrary-precision integers or fractions.

## Susceptibility, plus boundary conditions and the endpoint

Summing the selected-path estimate over all possible endpoints, including $G_L(0,0)=1$, and using the allocation and transfer inequalities gives
$$
 \chi_L=\sum_y G_L(0,y)\le
 1+e^{13\gamma}\kappa^5\frac{v(s_0)}{\min v}
 \sum_{n\ge1}(u\Lambda e^{-\gamma})^n .
$$
Let $u'=T_3(\gamma)/\Lambda$, where $T_3(x)=1+x+x^2/2+x^3/6$. The verifier checks $u_0\le u'<1$ exactly. Since $\gamma>0$, the geometric ratio is strictly below one at $u'$ and remains below one on a right neighbourhood. The bound is uniform in $L$ there.

Fix $K$ in this interval and let $X=\sup_{L\ge8,\ L\ {\rm even}}\chi_L(K)<\infty$. In uniform field $h$, the derivative of the periodic pressure per site is the magnetization $M_L(h)$. Spin-flip symmetry gives $M_L(0)=0$, and differentiation at zero gives $M'_L(0)=\chi_L(K)$. By GHS concavity, $M_L(h)\le hX$ for $h\ge0$. Integrating from zero to $h$ bounds the periodic pressure increment by $Xh^2/2$. Periodic and plus-boundary pressures per site have the same thermodynamic limit $p(h)$ at each fixed field (Friedli and Velenik, *Statistical Mechanics of Lattice Systems*, Chapter 3). Thus $p(h)-p(0)\le Xh^2/2$.

In each plus-boundary box every site's zero-field magnetization is at least $m^+(K)$ by monotonicity in the volume and translation invariance of the plus limit. GKS monotonicity in the field preserves that lower bound at $h\ge0$. Integrating the box-averaged magnetization and taking the same pressure limit gives $hm^+(K)\le p(h)-p(0)\le Xh^2/2$. Dividing by $h>0$ and sending $h\downarrow0$ yields $m^+(K)=0$. Monotonicity in $K$ and the right neighbourhood then give $K_c>\operatorname{atanh}u'$.

The final run gives $u'\approx0.21336198289207>u_0$. In lowest terms $u'=756349560178890836365994301292899571/3544912500000000000000000000000000000$. The program rounds down the rational sum $\sum_{k=0}^{11}(u')^{2k+1}/(2k+1)$ to a multiple of $10^{-10}$. Every omitted term of the atanh series is positive. The exact printed lower endpoint and its strict improvement over the requested threshold are checked before output.

## Embedded audits and prior work

* A packing audit writes 18-bit integers to unaligned chunks and checks their readback by scalar index, slice and reversed index array. It also checks packed penultimate row sums against ordinary integers.
* Three patterns at $s=0$ have a nonzero hub correlation and few surviving sites. Direct spin enumeration on all incident sites, with isolated spins cancelling, checks the ratio $N/E$ independently of the half-prism transform.
* A separate calculation rebuilds the prism along a different coordinate axis, chooses a spanning tree, and enumerates all $2^{23}$ even edge sets. Each non-tree edge and its tree path give a cycle. Choosing non-tree edges uniquely determines the tree edges of an even set, by removing leaves. Toggling the tree path between hubs gives all $2^{23}$ two-source sets. Histograms count the numbers of marked-marked and other selected bonds, each at most 50. With $i,j$ those two counts, the bucket index $51i+j$ fits signed 32 bits and each multiplicity is at most $2^{23}$. For axial-only, fully marked and asymmetric masks the resulting bivariate polynomials reproduce the full 64-panel integral certificates exactly. Rational midpoint and right-end values here use separate denominators. This independently tests the normalization across quadrature points.
* A second evaluation of the bond inequalities encodes both outer neighbours by physical step directions, groups by unordered endpoint types and shape, and uses the smallest integral in each group. For the vertex inequalities a second formula uses the degree, the number of paired directions, and the number of path directions among those paired. All 12 cases are checked.
* At memory 10 a coordinate implementation trims by explicit Manhattan distances, renames axes by first use, and enumerates all six physical directions. It checks every compressed row on a nonconstant vector and every ending shape/contact tag. Integer adjacency powers reproduce the known first ten SAW counts $6,30,150,726,3534,16926,81390,387966,1853886,8809878$. Through length six an independent depth-first search on physical coordinates checks the **entire weighted sum**, including the last tip's contacts. The matrix side evaluates exact integer powers with 16-bit digits and arbitrary-precision recombination. At these lengths any adjacent older vertex has age at most six and age plus distance at most seven, so all contacts are retained at memory 10.
* On the actual memory-18 graph a seeded coordinate audit checks decoded trie indices, suffixes, full rows and ending tags across all nonempty depths. Sampling is only an audit. The final supersolution check covers every row.

| Source | Lower bound on $K_c$ | Upper bound used or reported |
|---|---:|---:|
| Fisher (1967), with Fisher–Sykes walk bound | 0.2085 | |
| Fisher inequality with Pönitz–Tittmann (2000) | 0.2142 | |
| Fröhlich–Simon–Spencer (1976), with Watson's integral | | 0.2528 |
| Qiu, arXiv:2611.31872v1, preprint | 0.2164203058 | 0.2293910295 |
| Unmerged competing claim on the problem page (code not consulted) | 0.2165301914 | |
| This certificate | 0.2166910470 | 0.2528 (FSS) |

The lower-bound proof above rederives Qiu's Lemmas 3.2–3.8, allocation implication (Proposition 3.13), physical-path domination, transfer induction and the susceptibility criterion. Its external analytic inputs are the stated classical spin inequalities and boundary comparison. The upper endpoint is cited from J. Fröhlich, B. Simon and T. Spencer, *Commun. Math. Phys.* **50** (1976), 79–95, with G. N. Watson, *Quart. J. Math.* **10** (1939), 266–276. The first-ten walk counts are audit fixtures and have no role in the transfer inequality.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
