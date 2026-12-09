import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
# Step `OeisA247824…H4.R1.H2.R1`: split the two prime-counting bounds

`H2` of that reduction is a **conclusion-conjunction** of two lower bounds for the prime-counting function at
quite different scales:

    8190661670 ≤ π(204778727327)  ∧  21351698637 ≤ π(555157672301)

The conjunction is in the conclusion, so it splits into the two bounds, which are independent numerical
statements:

* `H1` — the bound at `X = 204778727327` (about `2.05 · 10^11`), i.e. `π(X) ≥ 8190661670`;
* `H2` — the bound at `Y = 555157672301` (about `5.55 · 10^11`), i.e. `π(Y) ≥ 21351698637`.

Nothing about one follows from the other: they concern different arguments, and the ratio `Y/X` (`≈ 2.71`) is
not the ratio of the claimed bounds (`≈ 2.61`), so neither is a rescaling of the other. Each is a finite
computation over its own interval, and `main` is the pair constructor. Splitting lets the two computations be
attacked (and checked) independently.
-/

-- Reduction OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H2.R1 of step
-- OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H2_R1

/-- The bound at the smaller argument. -/
def H1 : Prop := 8190661670 ≤ Nat.primeCounting 204778727327

/-- The bound at the larger argument. -/
def H2 : Prop := 21351698637 ≤ Nat.primeCounting 555157672301

theorem main : H1 → H2 →
    OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H2_R1
