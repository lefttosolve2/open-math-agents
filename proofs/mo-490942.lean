import OMAStatements.S_mo_490942
import Mathlib

-- Credit: @Oceanswave

/-!
Tonelli's theorem on `ℝ × ℝ`: for any `AEMeasurable` nonnegative function
`f : ℝ → ℝ → ENNReal` with respect to the product Lebesgue measure
`volume.prod volume`, the two iterated Lebesgue integrals agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro _ hf
  exact MeasureTheory.lintegral_lintegral_swap hf
