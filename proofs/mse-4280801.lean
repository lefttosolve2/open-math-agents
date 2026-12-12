import OMAStatements.S_mse_4280801
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4280801.main := by
  rintro ⟨q, hq⟩
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : Real.sqrt 2 = (((q ^ 2 - 9) / 6 : ℚ) : ℝ) := by
    push_cast
    rw [hq, h6]
    linear_combination (-(Real.sqrt 3 ^ 2) / 6) * h2 + (-(3 + 2 * Real.sqrt 2) / 6) * h3
  exact irrational_sqrt_two ⟨(q ^ 2 - 9) / 6, key.symm⟩
