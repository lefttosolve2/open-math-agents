import OMAStatements.S_mse_1645220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1645220.main := by
  intro x n hx hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxn : 0 < x / n := div_pos hx hn'
  have h1 : 1 + x / n < Real.exp (x / n) := by
    have := Real.add_one_lt_exp hxn.ne'
    linarith
  have h2 : (1 + x / n) ^ n < Real.exp (x / n) ^ n := pow_lt_pow_left₀ h1 (by positivity) (by omega)
  have h3 : Real.exp (x / n) ^ n = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rwa [h3] at h2
