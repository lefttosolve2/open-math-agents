# A lower certificate for the growth constant of fixed polyhexes

This computation gives $\lambda_H\ge 5.0754=\frac{25377}{5000}$. The one-sided enclosure uses the published upper endpoint $5.9047$ of [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9). Here $H(n)$ counts connected $n$-site sets of the triangular lattice up to translations, with no quotient by reflections or rotations. We use the existence of the exponential growth limit $\lambda_H$ as in the [problem statement](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals). The exact constant remains open.

## Provenance and changes

The conditioned catalogue for width 23, contact pruning, graph proposal and independent edge audit are adapted from [rough93, PR #243816](https://github.com/lefttosolve2/open-math-agents/pull/243816), revision [e5a941b5](https://github.com/rough93/open-math-agents/tree/e5a941b5b5ae961731369f75465ba1c2379d2b37/evidence/physics/growth-constant-polyhexes-triangular-lattice-site-animals/rough93-1). Its claim file gives 5.0740. That work credits [futurum-dev, PR #225129](https://github.com/lefttosolve2/open-math-agents/pull/225129), revision cb292f61adfc6e787fd006d575010c6cdd7226f0. The earlier twisted-cylinder argument also appears in [meowalka's PR #222614](https://github.com/lefttosolve2/open-math-agents/pull/222614).

This revision by meowalka with OpenAI Codex uses a catalogue budget of 100,000,000, a separate lower-bound program and exact integer tests on a dyadic vector to certify a tighter rational endpoint. Floating-point iteration proposes a graph and weights. The verification needs no claim about convergence or rounding of those proposals. Source and changes are provided under Apache-2.0.

## 1. Lifting a connected set

For $W=23$, the map $\pi(x,y)=x+Wy$ sends the six lattice steps $\pm(1,0),\pm(0,1),\pm(1,-1)$ bijectively to the integer jumps $\pm1,\pm W,\pm(W-1)$. Regard two integers differing by such a jump as adjacent.

For a finite connected set in this graph with minimum 0 choose a deterministic spanning tree rooted at 0. Lift every tree edge using the unique lattice step for its jump. The resulting plane set is connected, and all its vertices are distinct since they have distinct projections. If the lifts of two sets differ by translation, their projections also differ by translation. Each has minimum zero, so the projected sets are identical. Thus the construction injects the normalised integer sets into fixed polyhexes of the same size.

## 2. A finite graph with safe transitions

Start at occupied vertex zero and scan positive integers in order. Each live state decodes into a word on the $W$ preceding sites. Nonzero entries denote retained occupied sites, and equal nonzero labels certify a connection in the already occupied prefix. Several labels may belong to one physical component. Each physical component must have at least one retained site.

When adding an occupied vertex the possible earlier neighbours are at word positions $0,1,W-1$ (using zero-based positions). The direct successor joins the labels touching these positions to the new site. Both occupied and vacant moves forget the oldest position. Losing the last retained site of a label after the join is illegal. Every non-sink target must pass all of these checks.

* The direct update is legal.
* Every occupied site retained in the target occurs in the direct successor.
* Each nonzero target label uses sites from only one direct-successor label.
* Each nonzero direct-successor label has at least one site retained in the target.

The checker compares literal decoded words for both decisions from **every** live state. Any decision can instead go to a rejecting sink. The table offsets, coding ranges, absorbing sink, and the seed representing the single newest occupied site are checked. The four conditions preserve the invariant by induction. Forgetting sites or distinguishing labels previously known to be connected may weaken information. No two disconnected physical components can thereby be joined, and no physical component is lost. This reasoning applies to every live path from the seed regardless of reachability of other rows.

Complete any accepted prefix by occupying the next $W$ sites. The added block is connected by unit jumps, and every retained site has a $+W$ edge into the block. The resulting set is connected. Its maximum gives the length of the scanned prefix, and removing the final $W$ sites recovers all decisions. This is injective even across different prefix lengths.

## 3. From finitely many inequalities to a growth bound

Let $E(i)$ and $B(i)$ be the vacant and occupied successors, respectively, and $s$ the seed. The absorbing sink has index 0. A checked ordering in $W$ bands sends each vacancy to an earlier band or the sink. Therefore $W$ consecutive vacancies always reach the sink.

Write $p/q=\frac{25377}{5000}$ and $z=q/p$. On nonnegative vectors with $v_0=0$ define the positive linear operator

$$
(Q(z)v)_i=z\sum_{j=0}^{W-1}v_{B(E^j(i))}.
$$

It groups any allowed run of vacant decisions with the next occupied decision. The terminal zero terms are harmless. The checker verifies $v_s>0$ and $Q(z)v\ge v$ on every live row. In band order it first tests the sufficient inequality

$$
q v_{B(i)}+p v_{E(i)}\ge p v_i .
$$

Indeed $Q(z)v$ at $i$ equals $zv_{B(i)}$ plus $Q(z)v$ at $E(i)$, for which the desired bound has already been proved. If the short test fails, the checker tests the full inequality $q\sum_{j=0}^{W-1}v_{B(E^j(i))}\ge p v_i$.

Iteration gives $Q(z)^k v\ge v$. Each path with $k$ occupied decisions, stopping immediately after the last such decision, has weight $z^k$. For $k=0$ take the empty word. The total path weight from $s$ for each $k$ is at least $v_s/\max v>0$. The initial vertex and solid closing block add $W+1$ sites. The injections above give

$$
\sum_{n\ge1}H(n)z^n\ge z^{W+1}\sum_{k\ge0}\frac{v_s}{\max v}=\infty .
$$

By the root test $\lambda_H\ge1/z=p/q$, as claimed.

## 4. Checking the proposed vector exactly

Read each 32-bit word as an explicit dyadic number $v=m2^{e-150}$. With raw exponent $E$ and low 23 bits $f$, use $e=\max(E,1)$ and $m=f+2^{23}\mathbf1_{E>0}$. Negative encodings and exponent 255 are rejected. The sink and seed are checked from their bits. This defines the exact rationals being verified even for subnormal proposals.

For each row choose $K=63-\operatorname{bitlength}(p)-24$ and use the exact positive unit $2^{e_i-150-K}$. The right side in these units is the integer $R=p m_i2^K$. The program checks $K\ge0$, $R<2^{63}$ and $a m<2^{64}$ for $a\in\{p,q\}$ by worst-case bounds in Python integers.

Each child term in row units is $a m2^d$ with $d=e-e_i+K$. For negative $d$ a right shift rounds downward, with zero for 64 or more positions. For nonnegative $d$, first compare $a m$ with $\lfloor R/2^d\rfloor$. A larger value can be replaced by $R$ without forming the oversized product. Otherwise the left shift stays within $R$. Shifts of 63 or more with a positive term already exceed $R$. All accumulated sums use $L+\min(T,R-L)$ from $0\le L\le R$. Therefore neither a shift nor an addition can cause an overflow in the retained result. The final integer lower bound on the actual sum reaches $R$ on every accepted row. Different positive row units all certify the same rational vector.

## 5. Reproduction

Run **python3 -I -B run.py** with Python 3.12 and NumPy 2.2.6. On macOS **MallocLargeCache=0** can be set for this process to limit caching of freed large arrays. The program regenerates its graph, weights and all checks without a network or input files. The list **CANDIDATES** is tried from largest to smallest. Only an endpoint that passes all exact checks is printed. The legacy constant **CLAIM_LO** is unused in this version.

A local one-thread run on Apple silicon with network access and file writes disabled checked 99,999,996 live states and 199,999,992 state/decision pairs. Exactly 124,122 rows required the full vacant-chain comparison. The successful run took 346.385 seconds through the integer checks and used 1,648,066,560 bytes peak resident memory. These measurements apply to the local macOS sandbox. The project's Linux container may have different performance.

The following SHA-256 values describe this local run on a little-endian machine. They are diagnostic only. The proof checks a regenerated witness on every invocation.

* Transition array e5ffcb8a2bdbd926f7433c3532cd2c287b80746b3d610503b274cba020f16bc9
* Dyadic vector 8ad8fb03f9f6cb7b36650a63d6fd628cd2c0788b2124c89939ff75711f1efaf7

Additional small-graph checks compare all 24,576 length-12 decision words at widths 4 through 9 with direct connectivity after the solid closing block. All 17,361 accepted completions are connected. Deliberately corrupted sink and out-of-range successor IDs are rejected. Separate tests compare integer normalisation of extreme bit patterns against exact fractions and verify complete decision rows on small graphs. The production certificate relies on the exhaustive audit and the integer comparisons above.
