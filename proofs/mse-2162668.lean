import OMAStatements.S_mse_2162668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2162668.main := by
  intro n S h1 h2
  have hn1 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hn1] at h1
  rw [div_eq_iff hn2] at h2
  have h3 : (n : ℝ) = 4 := by linarith
  exact_mod_cast h3
