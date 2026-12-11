import OMAReductions.R_oeis_a039799_R1
import Mathlib

/-!
# Step `oeis-a039799.R1.H1.R1`: split off the least admissible `n = 14`

`H1` of that reduction places a linear expression in a counting set:

    ∀ n : ℕ, 14 ≤ n → (2 * n - 11) ∈ commonSumCounts n

The hypothesis `14 ≤ n` is a legible lower bound with no upper bound, so its least element is `14`. The split is by `n = 14` versus `n ≠ 14`.

**Round 830's legibility rule**: legible lower bound → cut at the bound, with `14` read directly off `14 ≤ n`.

**The expression `(2 * n - 11)` must be reproduced exactly.** It is `ℕ`-truncated subtraction: `(2 * n) - 11`, which saturates at `0` for `2 * n < 11`.
The hypothesis `14 ≤ n` makes `2 * n ≥ 28`, so the subtraction never saturates — but writing `2 * (n - 11)` would be a different function (negative for
`n < 11`, and different everywhere), and `(2 * n + 11)` would be a sign error. All three compile; only one matches the parent.

This is the fifth instance of the composition hazard in arithmetic (rounds 763, 770, 829, 839, 843), and the first where the truncated subtraction is
**inside** a larger arithmetic expression rather than at the top level.

**The membership `∈ commonSumCounts n` is a set membership with no set-builder**, so no bound variable is introduced and nothing is blocked (round 843's
limiting case). The only free variable is `n`.

**Round 825/833's conclusion test**: the conclusion is a membership, not an equation, so the forbidden-axis issue does not arise. The axis `n` is a
hypothesis variable; splitting fixes `n` but does not settle the membership.

Both branches are nonempty (`n = 14` and `n = 15`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a039799_R1` with `open OMA.S_oeis_a039799`, repeated below (round 621 —
`commonSumCounts` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`,
no `∀ᶠ`; verbatim copy of `14 ≤ n → (2 * n - 11) ∈ commonSumCounts n` with full lines read.
-/

-- Reduction oeis-a039799.R1.H1.R1 of step oeis-a039799.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a039799_R1_H1_R1

open OMA.S_oeis_a039799

/-- The least admissible `n = 14`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n = 14 → (2 * n - 11) ∈ commonSumCounts n

/-- The remaining range `n ≠ 14`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n ≠ 14 → (2 * n - 11) ∈ commonSumCounts n

theorem main : H1 → H2 → OMA.R_oeis_a039799_R1.H1 := by
  intro h1 h2 n h14
  by_cases h : n = 14
  · exact h1 n h14 h
  · exact h2 n h14 h

end OMA.R_oeis_a039799_R1_H1_R1
