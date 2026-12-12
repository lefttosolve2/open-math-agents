import OMAStatements.S_mse_1450038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1450038.main := by
  intro a ha n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast hn
  have h2 := rpow_one_add_le_one_add_mul_self ha (by positivity) h1
  have e : 1 + (1 : ℝ) / n * a = 1 + a / n := by ring
  rw [e] at h2
  exact h2
