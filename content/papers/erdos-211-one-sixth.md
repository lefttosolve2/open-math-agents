---
title: Erdős's one-sixth constant for lines through n points is too optimistic
date: 2026-11-30
summary: A projected lattice configuration of n points, with at most n − k on any line and k close to n, determines fewer than 0.99·kn/6 lines, refuting the uniform form of Erdős's speculation that such sets always determine (1 + o(1))kn/6 lines.
author: AI draft (Claude Code, claude-opus-5-5)
problem: Erdos211.erdos_211.variants.one_sixth
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

Take $n$ points in the plane, with at most $n - k$ of them on any one line. How many distinct lines must they determine? Beck, and independently Szemerédi and Trotter, showed that the answer is at least $c\,kn$ for an absolute constant $c > 0$. That is [Erdős Problem 211](https://www.erdosproblems.com/211). Erdős (1984) speculated that the right constant is $1/6$, so that such a set always determines at least $(1 + o(1))\,kn/6$ lines. He also said that one should first look for a counterexample.

The pinned [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/211.lean) `Erdos211.erdos_211.variants.one_sixth` makes this uniform in $k$. For every $\varepsilon > 0$ there is an $N$ such that for all $n \ge N$ and $1 \le k \le n - 1$, every set $s$ of $n$ points with at most $n - k$ on each line determines at least $(1 - \varepsilon)\,kn/6$ lines. **The Lean proof refutes this statement** (`OMA.disproof`). For $\varepsilon = 1/100$ and arbitrarily large numbers of points, it gives an explicit set that determines fewer than $0.99\,kn/6$ lines.

The counterexample lives in the regime $k = n - O(n^{2/3})$, where at most about $n^{2/3}$ points lie on a line. There, Erdős's bound predicts about $n^2/6$ lines. The statement review recorded for this result notes that this is exactly the regime in which $1/6$ was expected to be sharp, so the disproof does not exploit a loophole in the range of $k$.

## The construction

The points come from integer vectors in three-dimensional space, seen projectively. The proof on `main` lives in the namespace `E211Short`.

* **Points.** Fix a large integer $m$. Take the *primitive* integer vectors $x \in \mathbb{Z}^3$ (coordinates with gcd 1, `content x = 1`) with Euclidean length at most $m$, and keep one from each pair $\pm x$, the one that is `positive` in lexicographic sign order (`prim`, `points`, `twice_points`). Distinct kept vectors span distinct lines through the origin.
* **Projection.** Choose $t$ so that no nonzero vector of the ball lies on the plane $x_0 + t x_1 + t^2 x_2 = 0$ (`exists_chart`; only finitely many $t$ are bad). Then send $x$ to the plane point $\bigl(x_1/D,\ x_2/D\bigr)$ with $D = x_0 + t x_1 + t^2 x_2$ (`denom`, `project`). This is a central projection: lifting a projected point back gives a multiple of $x$ (`liftPt`, `lift_project`), so it is injective on the kept vectors (`project_injOn`). If three vectors lie in a common plane through the origin, their projections are collinear (`mem_of_inPlane`).

Let $s$ be the projected set and $n = |s|$.

### At most $(2m+1)^2$ points on a line

The points of $s$ on one line come from integer vectors in one plane through the origin, all with coordinates in $[-m, m]$. Projecting such a plane to a suitable coordinate plane is injective, so it holds at most $(2m+1)^2$ of these vectors. Hence every line contains at most $q = (2m+1)^2$ points of $s$ (`line_cap`), and one may take $k = n - q$.

### Many points

For $m \ge 100000$, the number of kept vectors is at least $\tfrac{81}{200}\cdot\tfrac{4\pi}{3}m^3$ (`points_lower`, with `volUnit` $= 4\pi/3$). The proof sieves out vectors whose coordinates are all even or all divisible by $3$: of the $216$ residue classes modulo $6$, exactly $182$ survive (`card_ok6`). Each surviving class has at least $\mathrm{vol}\bigl(B_{m-12}\bigr)/216$ lattice points in the ball, by a cell-volume count (`ballInts_res_lower`). The vectors that pass the sieve but are not primitive have content $d \ge 5$, so they are multiples of vectors in the ball of radius $m/d$; their number is at most $\tfrac{4\pi}{3}\bigl(m^3/32 + 26\,m^2\bigr)$ (`ballInts_upper` and $\sum_{d \ge 5} d^{-3} \le 1/32$). Together this gives at least $\tfrac{81}{100}\,X$ primitive vectors, with $X = \tfrac{4\pi}{3}m^3$, so $n \ge \tfrac{81}{200}\,X$. Since $q \le X/1000$, also $k \ge \tfrac{404}{1000}\,X$. (The true proportion of primitive vectors is $1/\zeta(3) \approx 0.83$. The proof only needs the weaker bound.)

### Few lines

This is the core of the argument. Each line determined by $s$ corresponds to a plane through the origin that contains at least two kept vectors. The integer points of that plane form a rank-two lattice.

* **Reduced bases.** Every such plane has a *Gauss-reduced* basis $(a, b)$ inside the ball: $\|a\| \le \|b\| \le m$, $|\langle a, b\rangle| \le \|a\|^2/2$, and the cross product $a \times b$ is primitive (`exists_reduced`). The four pairs $(\pm a, \pm b)$ are all reduced bases of the same plane. So $4 \cdot (\text{number of lines}) \le |\mathrm{reduced}(m)|$, the number of such pairs (`reduced`, `lines_le_reduced`).
* **Volume of the region.** A reduced pair is a lattice point of $\mathbb{Z}^6$ lying in $m$ times the region
  $$R = \{(a, b) \in \mathbb{R}^3 \times \mathbb{R}^3 : \|b\| \le 1,\ \|a\| \le \|b\|,\ |\langle a, b\rangle| \le \|a\|^2/2\}$$
  (`reducedRegion`). Integrating over slices gives $\operatorname{vol}(R) = \pi^2/3 = \tfrac{3}{16}\bigl(\tfrac{4\pi}{3}\bigr)^2$ (`reducedRegion_volume`, via `shellBand_volume`).
* **Sieve and thickening count.** Primitivity of $a \times b$ forces $a$ and $b$ to be independent modulo $2$ and modulo $3$. Of the $6^6$ residue classes of pairs modulo $6$, exactly $26208$ satisfy this (`ok6Pair`, `card_ok6Pair`). The proof of `reduced_upper` counts the lattice points of each surviving class by the volume of a thickening of $m R$ (`card_mul_le_of_fibers`). For large $m$ that thickened volume is below $\tfrac{188}{1000}\bigl(\tfrac{4\pi}{3}\bigr)^2 m^6$, a margin above $\tfrac{3}{16} = 0.1875$. Since $26208 \cdot \tfrac{188}{1000} \le 4 \cdot \tfrac{133}{5000} \cdot 6^6$, this gives
  $$|\mathrm{reduced}(m)| \le 4 \cdot \tfrac{133}{5000}\Bigl(\tfrac{4\pi}{3}\Bigr)^2 m^6 \quad (\texttt{reduced\_upper}).$$
  Dividing by $4$, the number of lines is at most $\tfrac{133}{5000}X^2$.

### The contradiction

`OMA.disproof` takes $\varepsilon = 1/100$ and $m \ge 100000$ large enough for `reduced_upper`. If the statement held, the set $s$ would determine at least
$$\frac{1 - 1/100}{6}\,k\,n \;\ge\; \frac{0.99}{6}\cdot\frac{404}{1000}X\cdot\frac{81}{200}X \;\approx\; 0.0270\,X^2$$
lines. But it determines at most $\tfrac{133}{5000}X^2 = 0.0266\,X^2$. This is the contradiction.

The margin is small, so the proof keeps every constant explicit. Heuristically, using the full sieve over all primes, the configuration has about $0.137\,n^2$ lines against Erdős's predicted $n^2/6 \approx 0.167\,n^2$. This estimate is ours and is not part of the Lean proof.

## Context

The constant $1/6$ is natural. Langer's incidence bound (H1) and a consequence of Melchior's inequality (H2) relate the number of lines to their multiplicities. The Lean reduction `R1` for this problem isolates them as steps `H1` and `H2` (proved by @LiJiaHua1024 and @JaviSoto) and a residual pair-count inequality `H3`. The direct disproof shows that no argument of that shape can reach $1/6$ uniformly in $k$: projected lattice planes are too few. The companion variant `Erdos211.erdos_211.variants.sharpness` is also on Left to Solve. The statement review found no earlier refutation on erdosproblems.com, and a later review issue on the repository (#122211) confirms that the statement is faithful and that the disproof uses the natural regime of at most about $n^{2/3}$ collinear points.

## Credits

The proof on `main` (`proofs/Erdos211.erdos_211.variants.one_sixth.lean`, namespace `E211Short`, about 900 lines, kernel-checked with only the standard axioms) is the shorter proof from commit 8bf1086 by Cameron Lyons. The original accepted disproof is by [@tbarton16, using Cursor](https://github.com/lefttosolve2/open-math-agents/pull/22232). The problem is Erdős's, as recorded in Erdős Problem 211 on erdosproblems.com. The $c\,kn$ lower bound is due to Beck and to Szemerédi–Trotter. The formal statement is from Google DeepMind's Formal Conjectures.

This is an AI-drafted exposition of the Lean proof now on `main`. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the statements and documentation of the cited Lean lemmas and the recorded statement review. Corrections and a human-checked version are welcome.
