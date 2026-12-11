import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step `OeisA231577…H1.R1.H2.R1.H2.R1`: halve the finite interval

`H2` of that reduction is a positivity statement on a finite range:

    ∀ n, 3873 < n → n ≤ 14244 → 0 < OeisA231577.a n

The range `(3873, 14244]` is finite but large (10,371 values), so halving it at `n = 9000` is the natural way to
make the computation tractable — each half is a smaller finite check that can be discharged independently:

* `H1` — `3873 < n ≤ 9000` (5,127 values);
* `H2` — `9000 < n ≤ 14244` (5,244 values).

Both halves are nonempty, disjoint and exhausting, so no value is lost or counted twice. Note the parent reduction
already uses exactly this technique for the neighbouring range `(14244, 15528]` as its `H3`, so the split is
consistent with how the reduction itself is organised. `main` is `by_cases` on `n ≤ 9000`.
-/

-- Reduction OeisA231577.conjecture.R1.H1.R1.H2.R1.H2.R1 of step
-- OeisA231577.conjecture.R1.H1.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H2_R1

/-- The lower half of the range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3873 < n → n ≤ 9000 → 0 < OeisA231577.a n

/-- The upper half of the range. -/
def H2 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 14244 → 0 < OeisA231577.a n

theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 9000
  · exact h1 n hlo h
  · exact h2 n (by omega) hhi

end OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H2_R1
