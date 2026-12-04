import OMAStatements.S_mse_3111184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3111184.main := by
  intro n hn
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he : Real.exp (n : ℝ) < 3 ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by omega)
  have h2 := (div_le_iff₀ hf).1 h1
  rw [div_pow, div_lt_iff₀ (by positivity)]
  calc (n : ℝ) ^ n ≤ Real.exp n * n.factorial := h2
    _ < 3 ^ n * n.factorial := by gcongr
    _ = n.factorial * 3 ^ n := by ring
