import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R3
import Mathlib

/-!
# Step `Mathoverflow17560…R3.H1.R1`: split on whether the middle log term vanishes

`H1` of that reduction is a three-term relation among powers of `log 2` and `log 3`:

    ∀ a b c d : ℕ, b ≠ 0 →
      (b : ℝ) * log 3 ^ 2 + ((a : ℝ) - d) * log 2 * log 3 - (c : ℝ) * log 2 ^ 2 ≠ 0

The split is by `a = d` versus `a ≠ d`, which is exactly whether the **middle term** `((a:ℝ) - d) * log 2 * log 3` vanishes:

* `H1` — `a = d`: the middle term is `0`, so the claim reduces to `b * log 3 ^ 2 ≠ c * log 2 ^ 2` — a **two-term** relation.
  This is where the irrationality content is clearest: it says `log 3 / log 2` is not `√(c/b)`, i.e. not algebraic of degree 2.
* `H2` — `a ≠ d`: all three terms survive, and the claim is the full quadratic-form non-vanishing — that the ternary quadratic form in
  `log 2`, `log 3` has no nontrivial integer zero with the given coefficients.

**Why `a = d` is the informative boundary.** It is not a range endpoint but the value at which the *algebraic shape* of the expression
changes: from a three-term form to a two-term one. That makes the two branches different kinds of statement — a degree-2 irrationality
claim versus a full quadratic-form claim — rather than the same claim at different parameters.

**Round 696/721 check:** the conclusion predicate is the disequality of the three-term expression with `0`. Neither branch's
hypotheses mention that expression (they are `b ≠ 0` and the split condition on `a, d`). The split condition `a = d` removes a term
but does not make the remaining disequality true without argument. No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

**The three-way branch classification (round 735):** the `a = d` branch is neither an identity nor uninhabited — take `b = 1`,
`c = 1`, `a = d = 0` and the two-term claim is `log 3 ^ 2 ≠ log 2 ^ 2`, a genuine (true) statement.

Both branches are nonempty (`a = d = 0` and `a = 0, d = 1` with `b ≠ 0`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3` and its `main` concludes
`type_of% @Mathoverflow17560.mathoverflow_17560`. Per round 663 that marker is **neither necessary nor sufficient** for
unaddressability — an identical marker was rejected at round 651 and accepted at 663 — so this is **tested** by `oma.sh check`
rather than predicted. It has no `open` line (verified, round 621); `Real.log` is used at its accessible name, so no extra open is
needed.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion
(round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — the three terms and their signs are
`+ b·log³²`, `+ (a−d)·log2·log3`, `− c·log2²`, all with `ℝ` casts on the natural coefficients; the sign pattern and casts were
reproduced exactly, since a flipped sign would change the statement while still compiling.

**Weight-class check (round 740):** conclusion is a single disequality with no existential — the filter is satisfied.

**On the rejected first candidate this round.** `Mathoverflow17560…R2.H1` (`∀ m > 1, ¬2∣m → ∀ n, 3^(log m/log 2) ≠ n`) was written
in full and rejected by `oma.sh check` in 0.43 s as unaddressable; the file was removed and no submission was made (rounds 651–652).
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R3.H1.R1 of step Mathoverflow17560.mathoverflow_17560.R3.H1
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H1_R1

/-- The case `a = d`, where the middle term vanishes. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, b ≠ 0 → a = d →
    (b : ℝ) * Real.log 3 ^ 2 + ((a : ℝ) - d) * Real.log 2 * Real.log 3 - (c : ℝ) * Real.log 2 ^ 2 ≠ 0

/-- The case `a ≠ d`, where all three terms survive. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, b ≠ 0 → a ≠ d →
    (b : ℝ) * Real.log 3 ^ 2 + ((a : ℝ) - d) * Real.log 2 * Real.log 3 - (c : ℝ) * Real.log 2 ^ 2 ≠ 0

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H1 := by
  intro h1 h2 a b c d hb
  by_cases h : a = d
  · exact h1 a b c d hb h
  · exact h2 a b c d hb h

end OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H1_R1
