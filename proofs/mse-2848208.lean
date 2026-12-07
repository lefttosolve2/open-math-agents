import OMAStatements.S_mse_2848208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2848208.main := by
  refine ⟨Real.sqrt 2 / 2, by positivity, ?_, ?_⟩
  · have h : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 2 ^ 2 / 8 - 2) * h2
