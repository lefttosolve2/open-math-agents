---
title: Two tiny circles of capacity one defeat full separation of lemniscates
date: 2026-11-30
summary: There is a closed set F of transfinite diameter 1, not contained in any unit disc, such that for every n ≥ 100 no monic degree-n polynomial with roots in F has n components in {|f| < 1}; this answers the universal reading of the first question of Erdős Problem 1042 negatively.
author: AI draft (Claude Code, claude-opus-5-5)
problem: Erdos1042.erdos_1042.variants.universal
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

Let $F \subset \mathbb{C}$ be closed and let $f(z) = \prod_{i=1}^{n} (z - z_i)$ be a monic polynomial with all roots $z_i$ in $F$. The set
$$\{z : |f(z)| \lt 1\}$$
is open. By the maximum modulus principle each of its connected components contains a root, so it has at most $n$ components. [Erdős Problem 1042](https://www.erdosproblems.com/1042) records a question of Erdős, Herzog and Piranian (1958): if $F$ has transfinite diameter (logarithmic capacity) $1$ and is not contained in any closed disc of radius $1$, can the set have the full $n$ components?

For the unit disc the answer is yes ($f(z) = z^n + 1$). Ghosh and Ramachandran (2024) answered the existential reading positively: for $F = [-2, 2]$ the monic Chebyshev polynomials give $n$ components for every $n$. For each closed lemniscate they also obtain full separation along an infinite subsequence of degrees. The pinned [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1042.lean) states the *universal* reading as `Erdos1042.erdos_1042.variants.universal`: for **every** such $F$, are there infinitely many $n$ with some $f$ giving $n$ components? It marks this as open.

**The Lean proof refutes the universal reading** (`OMA.disproof`). It builds one closed set $F$ with transfinite diameter exactly $1$, not inside any closed unit disc, such that for every $n \ge 100$ and every monic $f$ of degree $n$ with roots in $F$, the set $\{|f| \lt 1\}$ has fewer than $n$ components (`two_circle_counterexample`). Ghosh and Ramachandran conjecture the weaker statement that $\limsup_n C_n(F)/n = 1$ for every compact $F$ of capacity $1$. That conjecture is not addressed here.

## The counterexample

$F$ is the union of two very small circles, placed far apart and slightly distorted by Möbius maps (`circlePair`):
$$F = \Bigl\{\tfrac{t}{1-w} : |w| = r\Bigr\} \;\cup\; \Bigl\{t - \tfrac{t}{1-w} : |w| = s\Bigr\},$$
with radii
$$r = e^{-100000}, \qquad s = e^{-100000\sqrt{2}},$$
and a scale $t \ge 2$ chosen so that the transfinite diameter is exactly $1$ (done inline in `two_circle_counterexample`, rescaling with `diameter_scale`). The two pieces are images of circles under $w \mapsto t/(1-w)$ and $w \mapsto t - t/(1-w)$ (`mapA`, `mapB`), so each is a genuine circle. They lie near $t$ and near $0$. The scale makes $F$ too spread out to fit in a unit disc (also checked inline in `two_circle_counterexample`).

The key feature is that the ratio of the logarithms of the radii, $\log s / \log r = \sqrt{2}$, is **irrational**.

## Why full separation fails

Suppose $f$ has degree $n \ge 100$ and $\{|f| \lt 1\}$ has $n$ components. Then every root sits in its own component (`rootProduct_component_root`, `full_component_unique`). Say $k$ roots lie on the first circle and $l = n - k$ on the second (`CircleCoords`).

**Step 1: capacity one forces a balance.** The capacity of $F$ is controlled from below by a greedy product construction (`capacity_lower_of_greedy`, `capacity_ge_balLevel`). It is controlled from above by bounds on pairwise products of points in the two circles (`circlePair_upper_one`). With the weight $\theta = \sqrt{2}/(1+\sqrt{2})$, chosen so that $\theta \log r = (1-\theta)\log s$, these pin down the normalization.

**Step 2: separation keeps $|f|$ from being small near each cluster.** If the roots are fully separated, $\log|f|$ cannot be very negative deep inside a circle of roots (`log_lower_inside_cluster`, `log_lower_inside_affine`). The proof moves the root of a component radially outward and applies the minimum modulus principle on the truncated component. It combines this with Harnack estimates for the harmonic function $\log|f|$ around each circle (`harmonic_variation`, `lower_log_variation`, `upper_log_variation`) and an averaging identity in which the angular positions of the individual roots cancel (`balance_error`). Together these show that the roots must be shared between the two circles in the logarithmic ratio fixed by the radii, up to an error of order $1/n$ (`balanced_counts_bound`):
$$\bigl|\,k \log r - l \log s\,\bigr| \;\le\; \frac{24000}{n}.$$

**Step 3: an irrational ratio cannot be balanced** (inlined in `two_circle_counterexample`, via `irrational_sqrt_two`). With $\log r = -100000$ and $\log s = -100000\sqrt{2}$, Step 2 says
$$100000\,\bigl|k - \sqrt{2}\,l\bigr| \le \frac{24000}{n}.$$
But $k^2 - 2l^2$ is a nonzero integer, since $\sqrt{2}$ is irrational. So
$$\bigl|k - \sqrt{2}\,l\bigr|\cdot\bigl(k + \sqrt{2}\,l\bigr) = |k^2 - 2l^2| \ge 1,$$
and with $k + \sqrt{2}\,l \le 2n$ this gives $|k - \sqrt{2}\,l| \ge 1/(2n)$. That contradicts the bound above. So no polynomial of degree $n \ge 100$ with roots in $F$ separates all its roots.

Since full separation fails for all $n \ge 100$, it cannot happen for infinitely many $n$. This refutes the universal statement (`OMA.disproof`).

## Remarks

* The obstruction is arithmetic. Full separation of a two-piece set of capacity one requires the root counts on the pieces to approximate the ratio of the log-radii extremely well. A Diophantine gap (here, a Pell-type bound for $\sqrt{2}$) rules this out. If the ratio were rational, the counting argument would not obstruct separation.
* The proof uses only elementary potential theory: the transfinite diameter as defined, harmonicity of $\log|f|$, Harnack inequalities and the minimum modulus principle. It needs no equilibrium measures or Green's functions.

## Credits

The accepted disproof is credited on Left to Solve to [@tbarton16, using Cursor](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16365), the original accepted disproof. The Lean text this exposition explains is the shorter proof now on `main` by [@Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/pull/126047) (`proofs/Erdos1042.erdos_1042.variants.universal.lean`, namespace `Erdos1042Short`, about 1,050 lines, kernel-checked with only the standard axioms). The site classifies it as an open problem solved. The question is from Erdős, Herzog and Piranian (*Metric properties of polynomials*, J. Analyse Math. 6 (1958)), recorded as Erdős Problem 1042 on erdosproblems.com. The existential answer, the Chebyshev example and the lemniscate case are due to Ghosh and Ramachandran (2024), as cited in the formal statement. The formal statement is from Google DeepMind's Formal Conjectures.

This is an AI-drafted exposition of the accepted Lean proof. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The overview follows the statements and documentation of the cited Lean lemmas. Step 2 summarizes the analytic lemmas rather than following them line by line. The site's statement-review registry (`content/open_review.json`) already records a review of this exact variant dated 2026-11-28 (pull request #16365), citing erdosproblems.com/1042 and the pinned Formal Conjectures file. The erdosproblems.com page could not be fetched when this was drafted. Corrections and a human-checked version are welcome.
