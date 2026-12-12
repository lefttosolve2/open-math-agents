import OMAStatements.S_mse_1970992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1970992.main := by
  intro a b c d e f hb hd hf h1 h2 h3
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1 h2
  have h1' : (a : ℤ) * d < c * b := by exact_mod_cast h1
  have h2' : (c : ℤ) * f < e * d := by exact_mod_cast h2
  have hd' : (d : ℤ) = b * (e * d - c * f) + f * (c * b - a * d) := by linear_combination (d : ℤ) * h3
  have hb' : (0 : ℤ) ≤ b := by positivity
  have hf' : (0 : ℤ) ≤ f := by positivity
  have key : (b : ℤ) + f ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ e * d - c * f by linarith) hb',
      mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c * b - a * d by linarith) hf']
  exact_mod_cast key
