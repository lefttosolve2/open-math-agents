import OMAStatements.S_mse_512418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_512418.main := by
  intro n hn
  rw [Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) hf]
  have key : (0 : ℝ) < (n : ℝ) * n + n - 1 := by nlinarith
  nlinarith [mul_pos key hf]
