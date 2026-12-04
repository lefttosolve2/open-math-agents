import OMAStatements.S_mo_120115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨?_, ?_⟩
  · simp
  · have h : ∫ t : ℝ in Set.Ioi (1:ℝ), 1/t^2 = ∫ t : ℝ in Set.Ioi (1:ℝ), t ^ (-2 : ℝ) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
      show 1 / t ^ 2 = t ^ (-2 : ℝ)
      rw [Real.rpow_neg ht0.le, one_div]
      norm_cast
    rw [h, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
