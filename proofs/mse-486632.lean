import OMAStatements.S_mse_486632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_486632.main := by
  intro k hk1
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((k : ℝ) * (k + 1)) by
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) * (k + 1)) := by positivity
    linarith) k
  have e : (k : ℝ) * (1 / ((k : ℝ) * (k + 1))) = 1 / ((k : ℝ) + 1) := by
    field_simp
  rw [e] at hb
  exact hb
