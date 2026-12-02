import OMAStatements.S_mse_290322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_290322.main := by
  refine ⟨Real.sqrt (Real.sqrt 2), ?_, 2, ?_⟩
  · rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact irrational_sqrt_two
  · have h : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 := by ring
    rw [this, h, h2]
    norm_num
