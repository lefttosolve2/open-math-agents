import OMAStatements.S_mo_200811
import Mathlib

open MeasureTheory
open OMA.S_mo_200811


theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  have := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Nat.cast_nonneg (Z ω) : (0:ℝ) ≤ Z ω)) hZ m
  rw [le_div_iff₀ hm]
  linarith
