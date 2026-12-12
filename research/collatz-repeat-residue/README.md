# Recovering Collatz prefix residues from repeated parity factors

Ilakkuvaselvi Manoharan  
Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

December 10, 2026

## Exact finite converse

Fix a binary word and use the shortcut Collatz map. Applying the prescribed affine branches to an arbitrary integer \(n\) gives the formal rational state \(X_t(n)=(A_t n+C_t)/2^t\), where \(A_t=3^{o_t}\) is odd and \(o_t\) counts odd bits before position \(t\). These formal states are actual orbit states whenever \(n\) realizes the prescribed prefix.

Suppose the factors of length \(L\ge1\) at \(i<j\) match. Set \(k=j+L\), and let \(r\) be any integer realizing the prefix of length \(k\). Then for every integer \(n\),

\[
X_j(n)-X_i(n)\in 2^L\mathbb Z
\quad\Longleftrightarrow\quad
n\equiv r\pmod{2^k}.
\]

To prove it, clear the denominator \(2^j\). The left side is exactly divisibility of
\[
E(n)=(A_j-2^{j-i}A_i)n+C_j-2^{j-i}C_i
\]
by \(2^k\). The identical parity factors at \(i,j\) imply \(2^L\mid X_j(r)-X_i(r)\) by the classical parity-class theorem, so \(2^k\mid E(r)\). The coefficient of \(n\) is odd since \(j>i\). Subtract \(E(r)\) and cancel that odd coefficient modulo \(2^k\). This proves both directions.

For example, in the prefix odd–odd–even the first two parity bits agree. Their formal state gap is \((n+1)/2\), so requiring an even integral gap recovers exactly \(n\equiv3\pmod4\), the residue for the first two odd inputs.

## The exact escape class

For an infinite word, each bit after both symbols have appeared has an earlier equal bit. Thus length-one repeats alone provide the exact seed residue at every subsequent depth. For a constant word the same statement holds after the first bit. More generally, any collection of matching pairs with unbounded endpoints \(j+L\) gives the same intersection of seed residues.

Let \(r_k\) be the least positive representative of the prefix of length \(k\). Either the \(r_k\) grow without bound or their nondecreasing sequence stabilizes at a positive integer \(n\). In the first case, for any finite cap \(B\), a sufficiently deep repeat with \(r_k>B\) excludes every integer \(1\le n\le B\) in a single exact congruence. In the second case, the stabilizing \(n\) satisfies every repeated-factor congruence and its actual trajectory has the prescribed word. In particular, any proposed \(n>0\) that fails to realize the word is excluded by a finite repeated-factor congruence.

Now impose no descent and require the word to be non-eventually-periodic. The remaining words are exactly those whose unique 2-adic seed is a positive integer and whose ordinary trajectory stays at or above that seed. Every such trajectory is divergent, because a repeated state would make the word eventually periodic. Conversely, recentering a divergent positive orbit at its least value gives a word in this class. The earlier magnitude exclusion adds no obstacle for such a trajectory: its equal-factor gaps are nonzero multiples of \(2^L\), hence automatically have magnitude at least \(2^L\).

## Open hypothesis

For every non-eventually-periodic parity word whose prefix residues stabilize at a positive integer \(n\), some prescribed state \(X_t(n)\) is less than \(n\). This is equivalent to absence of divergent positive Collatz orbits. A separate argument would still be needed for the nontrivial cycle case. The exact converse shows that reorganizing the residue tests into repeated factors leaves this same open arithmetic condition.

The finite argument uses the classical parity-class theorem and affine branch formulas. See [Terras on stopping times and parity classes](https://doi.org/10.4064/aa-30-3-241-252) and [Bernstein and Lagarias on the 2-adic conjugacy](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13). The preceding finite gap bound is in [LemmaPilot PR #12](https://github.com/ilakkmanoharan/LemmaPilot/pull/12) and [Left to Solve PR #251056](https://github.com/lefttosolve2/open-math-agents/pull/251056).

## Lean verification

Lean 4.33.1 in GitHub Codespaces checked the two integer-arithmetic declarations. Run `lake env lean /absolute/path/CollatzRepeatResidue.lean` from a Lean 4.33.1 mathlib project. Both `cancel_odd` and `repeat_residue` print `propext`, `Classical.choice`, and `Quot.sound`. The second theorem takes divisibility at a known prefix realizer as a premise. The parity-class identification and infinite-word consequences are paper proofs.

## A sufficient tail-density hypothesis for the parity-count frontier

Fix an eligible seed in the residue-27 branch of [Left to Solve reduction PR #248096](https://github.com/lefttosolve2/open-math-agents/pull/248096). After the common 19 ordinary steps, the maximal odd shortcut run of length k, and the maximal halving run of length e, write v for the resulting odd state. The outstanding positive deficit is D = 39 + 10k − 17e.

**Open sufficient hypothesis.** For every such v with D > 0, if o_v(t) counts the odd inputs in its first t shortcut steps, then liminf as t tends to infinity of o_v(t)/t is less than 17/27.

**Conditional implication.** A segment of t shortcut steps comprises t + o_v(t) ordinary steps and exactly t even ordinary inputs. Its contribution to the outstanding deficit is 27 o_v(t) − 17t. Under the hypothesis, some ε > 0 and arbitrarily large t satisfy o_v(t)/t ≤ 17/27 − ε. Take one with 27εt ≥ D. Then D + 27 o_v(t) − 17t ≤ 0, which supplies the required crossing for the residue-27 residual hypothesis in PR #248096.

The density hypothesis is stronger than existence of a crossing for a single seed. The repeated-factor congruences establish exact residue information. The conditional implication is verified in Lean. The density hypothesis remains open.

### Lean verification and exact reduction placement

[`CollatzTailDensity.lean`](CollatzTailDensity.lean) checks the ordinary orbit endpoint and the exact even-input count for a shortcut prefix with `t` steps and `o` odd inputs. It then proves that the density premise pays any fixed natural deficit and specializes the result to `27*m + 39 + 10*k ≤ 44*E_m + 17*e`.

`DensitySlack` expresses the strict density threshold using an integer denominator `b > 0`. For arbitrarily large `t` it requires `b*(27*o) + t ≤ b*(17*t)`. For positive `t` this is a fixed frequency slack of `1/(27*b)` below `17/27`. This expresses the liminf condition by a rational margin, using the Archimedean property in the paper interpretation. The Lean file takes this integer formulation directly.

Reproduced in GitHub Codespaces using Lean 4.33.1 with Mathlib, with `-DautoImplicit=false -DrelaxedAutoImplicit=false`. The declarations `shortcut_prefix`, `densitySlack_pays`, and `residue27_residual` depend only on `propext`, `Classical.choice`, and `Quot.sound`. To reproduce in the pinned Left to Solve Mathlib environment, run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false CollatzTailDensity.lean`.

A focused Codespaces check composed this theorem with the exact Lean file from [PR #248096](https://github.com/lefttosolve2/open-math-agents/pull/248096). Under the matching parent statement and ordinary Collatz definition, Lean verified the implication to that PR's full residue-27 hypothesis and then, with its other-residue hypothesis, to the parent parity-count leaf. Both bridge declarations reported the same three axiom dependencies. The focused check used a local copy of the parent declaration. The upstream checker verdict is separate.

This is a sufficient subreduction of H2. PR #248096 is pending, so H2 is not a registered child target yet. The density condition is stronger than a single crossing, and this result supplies the implication rather than a proof of the condition.

### Density slack is equivalent to reaching 1

[CollatzTailDensityCutoff.lean](CollatzTailDensityCutoff.lean) proves `densitySlack_iff_hits_one`: for every positive natural seed, the integer rational-slack premise is equivalent to the existence of a shortcut iterate equal to 1. This applies to each positive odd residual state in the residue-27 hypothesis of [PR #248096](https://github.com/lefttosolve2/open-math-agents/pull/248096).

For the forward direction, while the prefix stays at or above 256, an even shortcut multiplies by 1/2 and an odd shortcut multiplies by at most 769/512. The checked comparison 769^17 ≤ 2^27 · 256^17 gives a product bound. Arbitrarily large slack in the score 17t − 27o forces the orbit below 256. Lean checks all 255 positive starts below 256 by kernel computation. For the reverse direction the shortcut cycle 1 → 2 → 1 adds one odd input per two steps, producing the required slack after any finite initial segment.

The example `residue27_q9_densitySlack` applies to n = 36,891. Its residual state is 44,321, with k = 0, e = 2 and deficit 5. Lean verifies that this tail hits 1 after 49 shortcut steps. `small_tail_residual` also gives the residual parity inequality whenever its tail is positive and below 256.

GitHub Codespaces verified the two files with Lean 4.33.1 and strict implicit settings. The product bound, finite convergence table and exact q = 9 example use `propext` and `Quot.sound`. The cutoff theorem, equivalence and small-tail residual theorem also use `Classical.choice`. With the pinned Mathlib environment, run:

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o CollatzTailDensity.olean CollatzTailDensity.lean
LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH} lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false CollatzTailDensityCutoff.lean
```

On the entire residue-27 residual family, proving the density premise now amounts to proving that every eligible tail reaches 1. That universal claim remains open. The equivalence gives no independent shortcut to proving it.
