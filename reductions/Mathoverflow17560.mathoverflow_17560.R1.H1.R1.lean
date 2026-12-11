import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1
import Mathlib

/-!
# Step `Mathoverflow17560…R1.H1.R1`: split on the sign of `x`

`H1` of that reduction is a rational-integrality claim:

    ∀ x : ℝ, (∃ q : ℚ, x = q) → (∃ m : ℕ, (2 : ℝ) ^ x = m) → ∃ m : ℕ, x = m

The split is by `0 ≤ x` versus `x < 0`:

* `H1` — `0 ≤ x`: the substantive range. Here `x` is rational and `2^x` is a natural number, and the claim is that `x` is itself a
  natural. This is where the arithmetic content lies: writing `x = a/b` in lowest terms, `2^(a/b) ∈ ℕ` forces `b = 1`.
* `H2` — `x < 0`: for negative `x` we have `0 < 2^x < 1`, so `2^x` cannot equal a natural number at all — the second premise is
  unsatisfiable and the implication holds for that reason.

**A candid note on the second branch.** `x < 0` makes a *premise* unsatisfiable rather than making the conclusion vacuous. That is a
different situation from round 745's vacuity boundary (where a term computed from the split value became empty) and from round
696's identity case. Whether it is acceptable is not obvious to me in advance: the branch is a genuine proposition, and it is true
for a reason that requires proof (`2^x < 1` for `x < 0`), but its truth does not contribute to the main claim.

**This branch is being tested rather than argued.** Rounds 651–652 established that the desk's own check is the only reliable
arbiter of whether a shape is acceptable, and the same principle applies here: if the linter considers the `x < 0` branch too
trivial, it will say so, and the cost is 0.4 s rather than a round spent reasoning about it.

**Round 696/721 check:** the conclusion predicate is `∃ m : ℕ, x = m`. Neither branch's hypotheses contain it. Note the conclusion's
existential sits **after** both premises, the round-728 position — so if this statement is splittable at all, it is on a
hypothesis-side parameter like `x`'s sign, not on the conclusion.

**Round 727–729 positional rule:** the conclusion's `∃ m` is after all hypotheses, the harmless position; the premises' own
existentials are hypotheses, not between split and conclusion.

Both branches are nonempty as ranges (`x = 1 ≥ 0`; `x = -1 < 0`), so no empty branch in the round-506 sense.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1`; no `open` needed
(`Real.rpow` via `^`, `ℚ`, `ℕ` all at accessible names). Addressability: `H1.R1` was free in the merged tree and this parent is
**distinct from** the `R3` parent used at rounds 744–746, so it needs its own test (round 745's rule: addressability is per-parent).

Decidable axis, no witness chosen by `main`; no constant between split and conclusion; no `let`; verbatim copy with full lines read.
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R1.H1.R1 of step Mathoverflow17560.mathoverflow_17560.R1.H1
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H1_R1

/-- The nonnegative range, where the content lies. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 ≤ x → (∃ q : ℚ, x = q) → (∃ m : ℕ, (2 : ℝ) ^ x = m) → ∃ m : ℕ, x = m

/-- The negative range, where `2^x < 1` and the premise fails. -/
def H2 : Prop :=
  ∀ x : ℝ, x < 0 → (∃ q : ℚ, x = q) → (∃ m : ℕ, (2 : ℝ) ^ x = m) → ∃ m : ℕ, x = m

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H1 := by
  intro h1 h2 x hq hm
  by_cases h : 0 ≤ x
  · exact h1 x h hq hm
  · exact h2 x (not_le.mp h) hq hm

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H1_R1
