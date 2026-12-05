import OMAStatements.S_mse_2206609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2206609.main := by
  intro m hm
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by exact_mod_cast hm)
  have h2 : ((m - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (m - 1) := by exact_mod_cast (m - 1).lt_two_pow_self
  have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
  linarith
