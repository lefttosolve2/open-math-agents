import OMAStatements.S_mse_503995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_503995.main := by
  intro h
  obtain ⟨q, hq⟩ := h 2 (1 / 2) (by norm_num)
  have h1 : ((2 : ℚ) : ℝ) ^ (((1 / 2 : ℚ)) : ℝ) = √2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [h1] at hq
  exact irrational_sqrt_two ⟨q, hq.symm⟩
