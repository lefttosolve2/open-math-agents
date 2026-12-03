import OMAStatements.S_mo_120115
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨?_, ?_⟩
  · simp
  · have h : ∫ t : ℝ in Ioi (1:ℝ), t ^ (-2:ℝ) = 1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
    have e : (∫ t : ℝ in Ioi (1:ℝ), 1/t^2) = ∫ t : ℝ in Ioi (1:ℝ), t ^ (-2:ℝ) := by
      refine setIntegral_congr_fun (measurableSet_Ioi (a := (1:ℝ))) ?_
      intro t ht
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      simp only
      rw [Real.rpow_neg ht0.le, one_div]
      norm_num
    rw [e, h]
