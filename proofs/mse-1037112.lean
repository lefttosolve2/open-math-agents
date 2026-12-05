import OMAStatements.S_mse_1037112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1037112.main := by
  have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have p3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have a : 2 / 3 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ p2]; linarith
  have b : 1 / 2 < 1 / Real.sqrt 3 := by rw [lt_div_iff₀ p3]; linarith
  linarith
