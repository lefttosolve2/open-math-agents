import OMAStatements.S_mse_629157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_629157.main := by
  rintro ⟨q, hq⟩
  have h : ((5 - q ^ 3 : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    linarith
  exact irrational_sqrt_two ⟨_, h⟩
