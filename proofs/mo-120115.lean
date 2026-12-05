import OMAStatements.S_mo_120115
import Mathlib

/-!
The first integral is the length of `(0,1]`. For the second, rewrite `1/t^2` as `t^(-2)` on `(1,∞)` and
use `integral_Ioi_rpow_of_lt`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨by simp, ?_⟩
  have h : (∫ t : ℝ in Ioi (1:ℝ), 1/t^2) = ∫ t : ℝ in Ioi (1:ℝ), t^(-2:ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [Real.rpow_neg (zero_lt_one.trans ht).le, Real.rpow_two, one_div]
  rw [h, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
