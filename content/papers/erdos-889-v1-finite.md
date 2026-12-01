---
title: Only finitely many n have v₁(n) = 1
date: 2026-11-30
summary: For all but finitely many n, some n + k with k ≥ 1 has at least two prime factors that divide none of n, n+1, …, n+k−1; this answers a finiteness question of Erdős and Selfridge (Erdős Problem 889).
author: AI draft (Claude Code, claude-opus-5-5)
problem: Erdos889.erdos_889.variants.v1_eq_1_finite
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

Erdős and Selfridge (*Some problems on the prime factors of consecutive integers*, Illinois J. Math. 11 (1967), 428–430) studied which prime factors are *new* along a run of consecutive integers. For $n \ge 0$ and $k \ge 0$, let $v(n, k)$ be the number of prime factors of $n + k$ that divide none of $n, n+1, \dots, n+k-1$. Put
$$v_1(n) = \sup_{k \ge 1} v(n, k).$$
So $v_1(n) = 1$ means that each of $n+1, n+2, \dots$ brings in at most one new prime. [Erdős Problem 889](https://www.erdosproblems.com/889) records their questions. The main one, whether $v_0(n) \to \infty$, is still open. One question asks: **does $v_1(n) = 1$ have only finitely many solutions?**

The pinned [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/889.lean) is `Erdos889.erdos_889.variants.v1_eq_1_finite`: the set $\{n : v_1(n) = 1\}$ is finite. **The Lean proof establishes it** (`OMA.solution`). The odd solutions are among $1, 3, 7, 15$. The even ones are all below an explicit, astronomically large bound, $2^{2^{1000000}}$.

## Step 1: a finite window

The proof was built on Left to Solve as a reduction `R1` (by @dk8827) with three steps.

**H1, which primes count** (`v_eq`, `card_le_one_of_large`, `OMA.assembled_step_1`). For $k \ge 1$, the new primes of $n + k$ are exactly its prime factors $p \gt k$:

* A prime $p \le k$ dividing $n + k$ also divides $n + k - p$, which is earlier in the run.
* A prime $p \gt k$ cannot divide both $n + k$ and an earlier $n + i$, because $0 \lt k - i \lt p$.

If $k^2 \ge n$, two new primes would have product at least $(k+1)^2 \gt n + k$, so there is at most one. For $n \gt 0$ we also have $v_1(n) \ge 1$ (`exists_one`, which requires $0 \lt n$). So for $n \gt 0$, $v_1(n) = 1$ holds exactly when
$$\#\{p \text{ prime} : p \mid n + k,\ p \gt k\} \le 1 \quad \text{for every } 1 \le k \text{ with } k^2 \lt n.$$
The case $n = 0$ is separate: every prime divisor of $0 + k$ already divides the earlier term $0$, so $v(0, k) = 0$ for all $k \ge 1$ and $v_1(0) = 0$. Thus $0$ is not a solution, even though the displayed condition holds vacuously there; the Lean assembly treats $n = 0$ on its own before applying the window lemma.

## Step 2: odd n (H2)

Let $n$ be odd with this property, proved by @dk8827 (`odd_values`, `OMA.assembled_step_2`).

* **$k = 1$.** The even number $n + 1$ has at most one prime factor above $1$, so it is a power of two: $n = 2^a - 1$.
* **$k = 2$.** Then $n + 2 = 2^a + 1$ has at most one prime factor above $2$. Being odd, it is a prime power. For $a \gt 3$ a prime power of the form $2^a + 1$ is a prime (`prime_power_plus_one`), so it is a Fermat prime and $a = 2^s$.
* **$k = 5$.** Now $n + 5 = 2^{2^s} + 4 = 4\,(2^{2^s - 2} + 1)$. The exponent $2^s - 2$ is $2 \bmod 4$, so the Aurifeuillean identity
$$4x^4 + 1 = (2x^2 + 2x + 1)(2x^2 - 2x + 1)$$
splits the second factor into two coprime pieces. Each piece has a prime factor larger than $5$ (`fermat_shift_has_two_primes`). That gives two new primes at $k = 5$, a contradiction once $s \ge 4$.

The remaining small cases, $n \lt 256$, are checked by computation (`bounded_odd`, `decide +kernel`). The odd solutions are $n \in \{1, 3, 7, 15\}$.

## Step 3: even n (H3)

This is the substantial part, proved by @MrSeizy (section `OMA.E889Even`). It shows that no even $n \ge 2^{2^{1000000}}$ has the property (`finite_window`, `exclude_large`).

**First hits are smooth.** Fix a scale $P$. For every prime $p \le P$ not dividing $n$, look at the first multiple of $p$ in $(n, n + P]$, say $n + k$. Then $p \le P$ is a new prime for $n + k$. Since $n + k$ has at most one new prime, every other prime factor of $n + k$ is old, hence at most $k \lt p \le P$. So **every hit is $P$-smooth**. Distinct primes give distinct first hits. This "two-prime" observation is credited in the file to @rorcores's sibling proof. So there are about $\pi(P)$ hits, all $P$-smooth and all inside an interval of length $P$ (`smoothHits`, `card_hits`, `primes_lower`).

**Counting the hits.** The proof takes $P = B^{64}$ with $B = 2^t$, where $t \approx \log_2 \log_2 n$. It then disposes of the hits in three groups:

* Hits whose residual cofactor is large are few (`residual_exp_le`, `residual_product`).
* A *giant* is a prime $q \le P$ whose full power $q^{v_q(x)}$ in a hit $x$ exceeds $P$. Such a power can occur in at most one hit (`disjoint_giants`, `giant_budget`). This is how a hit can be $P$-smooth and still contain a giant.
* The remaining hits are, almost all, of the form $c \cdot u^a$: a small coefficient $c$ times a power of a single large base $u$ (`base_single`, `singles_bound`).

**Nearby powers are far apart.** Two such hits $c\,u^a$ and $e\,(u+h)^a$ with small $c, e, h$ cannot both lie in the same short interval (`short_power_gap`). The argument is a polynomial identity. Applying the Euler-type operators $f \mapsto X f' - m f$ (`strip`) to a binomial expansion produces integers $U, V$ with
$$(u+h)^a V - u^a U = E, \qquad u^{a-d-1} \le E \le \text{small},$$
which is `nearby_power_approx`. This shows the two weighted powers differ by more than $B^{64}$.

At this scale the supply of primes up to $P$ exceeds the combined budget of all three groups. That contradiction is `exclude_large`, with the numerical condition `polynomial_scale`. So every even solution satisfies $n \lt 2^{2^{1000000}}$, and the set of solutions is finite.

## Remarks

* The bound is effective but enormous. The proof does not list the even solutions. Erdős and Selfridge's related result that $v_0(n) \gt 1$ except for $n \in \{0, 1, 2, 3, 4, 7, 8, 16\}$ is a separate variant in the same Formal Conjectures file.
* The main question of Problem 889, whether $v_0(n) \to \infty$, and its generalization $v_l(n) \to \infty$ remain open. This result only shows that $v_1(n) \ge 2$ eventually.

## Credits

The result is credited on Left to Solve to @dk8827 (reduction `R1` and the odd case `H2`, using Codex and GPT-6.2 Sol), with steps by @ivillar (`H1`, using Claude Code and claude-opus-5-5, [PR 7641](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7641)) and [@MrSeizy](https://github.com/lefttosolve2/open-math-agents/pull/23442) (`H3`, the even case, using Codex and GPT-6.2 Astra). The assembled proof is `proofs/Erdos889.erdos_889.variants.v1_eq_1_finite.lean` (about 1,200 lines, kernel-checked with only the standard axioms). The site classifies it as an open problem solved. The question is Erdős and Selfridge's (1967), as recorded in Erdős Problem 889 on erdosproblems.com. The formal statement is from Google DeepMind's Formal Conjectures.

This is an AI-drafted exposition of the accepted Lean proof. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the statements and documentation of the cited Lean lemmas. Step 3 summarizes the counting lemmas rather than following them line by line. Corrections and a human-checked version are welcome.
