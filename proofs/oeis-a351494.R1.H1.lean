import OMAReductions.R_oeis_a351494_R1
import Mathlib

-- Step oeis-a351494.R1.H1
-- Credit: @faddat

/-! A rational root `x` of `n x^2 + 2 x - 1` gives `n + 1 = (n x + 1)^2`, a rational square,
hence (`Rat.isSquare_natCast_iff`) a square of a natural number. -/

theorem OMA.solution : OMA.R_oeis_a351494_R1.H1 := by
  unfold OMA.R_oeis_a351494_R1.H1
  intro n hn hns x hx
  apply hns
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨(n : ℚ) * x + 1, ?_⟩
  push_cast
  linear_combination (-(n : ℚ)) * hx
