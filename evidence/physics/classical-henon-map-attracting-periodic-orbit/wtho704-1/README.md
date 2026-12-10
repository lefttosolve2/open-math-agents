# No attracting cycle of period 1 through 66 in Hénon’s quadrilateral

For the classical Hénon map with $a=7/5$ and $b=3/10$, the program encloses the requested quantity in **[0, 1/67]**. It excludes sinks of each period from 1 through 66. A sink of greater period and the absence of sinks both remain consistent with this interval.

The sign-word construction and the coarse cyclic filters build on GitHub contributor `laurilehtinen`’s period-64 verifier. This version adds periods 65 and 66, checks the two windows crossing the gap against the marked block, and replaces the multiprecision finisher with an exact integer certificate. [Period-64 source at the commit used](https://github.com/laurilehtinen/open-math-agents/blob/116b867a5a83454e2e495741a45b31132a164ce6/evidence/physics/classical-henon-map-attracting-periodic-orbit/laurilehtinen-1/run.py) · [Original derivation](https://github.com/lefttosolve2/open-math-agents/pull/242178)

## Why the search covers every sink

Along a cycle the delay coordinates satisfy $10x_{i+1}=10+3x_{i-1}-14x_i^2$. Every point in the specified quadrilateral has $-133/100\le x_i\le132/100$. Both closed sign intervals include zero. Searching their union covers the full projection of the quadrilateral.

Let $P$ be the period derivative and $r=\rho(P)^{1/p}$. A sink must have $\sqrt{3/10}\le r<1$, since $|\det P|=(3/10)^p$. Propagate an eigenvector for a multiplier of largest modulus and choose the phase maximizing $r^{-i}|u_i|$. After division by the nonzero marked coordinate and taking real parts, $u_0=1$ and $|u_i|\le r^i$ for all integer $i$. This applies to complex multipliers too. Bounds for the past and future tangent equations use $(11/6,3/4)$ when $r\le3/4$ and $(4/3,1)$ when $r\ge3/4$. These two ranges cover every possible sink.

The program builds ordinary sign windows of lengths 18 and 20, then a 49-coordinate window spanning 11 past steps, the marked coordinate, and 37 future steps. It intersects repeated coordinates modulo $p$ for $p\le49$. For $p=49+g$, it joins a 21-bit left extension with the right window. They share the central 25 signs and $21-g$ signs at the outer seam. Even for $p=66$ there are four shared signs. Individual packed streams have at most 59 bits. The period itself is never packed into a single integer.

With zero at the first gap coordinate, the additional ordinary windows cover offsets $[-10,9]$ and $[g-10,g+9]$. Each shares ten coordinates with the marked window. Two enclosing boxes that are disjoint on any of those coordinates cannot describe the same orbit. Every retained lookup used to fill the gap must exist.

## Arithmetic and final certificate

The ordinary and marked windows use integers in units of $2^{-22}$. Lower bounds round down and upper bounds round up. Products verify the integer square-root guesses. A sign interval has centered radius below $0.67D$, where $D=2^{22}$. The forward affine slopes are bounded by $5+1/1024$ and the reverse slopes by $3+1/1024$, from their pivot tests. Those bounds and the clipped coordinate domain bound the live affine numerators by $200\cdot1024D^2<2^{63}$. Tangent-strip shifts have separate integer overflow checks.

The intermediate binary64 contractions use explicit outward margins. Input coordinates stay inside $[-1.4,1.4]$. The affine pivot must have magnitude at least $1/4$, so forward and backward slopes have magnitudes at most 40 and 12. The residual padding scales with sums of absolute operand magnitudes, including during cancellation. The base relative allowance is $10^{-12}$ and the additive allowance is $10^{-13}$. Square-root arguments are expanded by $10^{-12}$ before taking a root. The tangent-strip cap and final radius are additionally rounded toward positive infinity. The aligned closed children of every subdivision share their midpoint. The source linked above gives the underlying recurrences.

The final test converts each incoming binary64 endpoint by its exact integer ratio and rounds outward onto a $2^{-144}$ grid. It bounds the trace by multiplying interval matrices with arbitrary-size integers. Since $\det P=(-3/10)^p$, both multipliers inside the unit disk imply $-1-\det P<\operatorname{tr}P<1+\det P$. The signs of the determinant and the endpoint comparisons are exact.

If the trace test is inconclusive, put $F_k(x)=10x_{k+1}-3x_{k-1}-10+14x_k^2$ and choose a dyadic center $m$. The identity $F(x)-F(m)=J_s(x)(x-m)$ has diagonal contribution $14(x_k+m_k)$. NumPy proposes a matrix $Y$, rounded to multiples of $2^{-48}$. Every zero satisfies $x=m-YF(m)+(I-YJ_s(x))(x-m)$ for **any** such matrix. Python integers evaluate that enclosure and intersect it with the incoming box. A singular numerical inverse leaves the box intact. An unresolved box or a subdivision budget exhaustion prevents the program from returning a successful interval.

## Reproduction

Run `python -I run.py` with Python 3.12 and NumPy, using one numerical-library thread. The program reads no data files. A macOS rerun with Python 3.12.16 and NumPy 2.3.5 took **200.1 seconds** and used **565 MiB** of peak resident memory rounded up. It checked **32,950,562** candidate boxes after the sign and seam filters. Period 65 contributed 7,658,761 and period 66 contributed 12,120,142. There were 187 calls to the dyadic finisher and no unresolved candidates.

A separate run omitting the new seam intersections checked 33,597,255 candidate boxes and returned the same interval. Direct cyclic indexing agreed with the packed-window indexing on 3,400 test words across periods 50–66. The finisher excluded the two known saddle fixed points and the period-two saddle. With the constant forcing changed to zero for a control, it retained the attracting origin at return lengths 1, 2, 7, 65 and 66.
