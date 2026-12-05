import OMAStatements.S_mse_236987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_236987.main := by
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have ht : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have p2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have p3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have p4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
  have key : (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 1)) ^ 2 < (Real.sqrt (n : ℝ) * (((n : ℝ) + 1) ^ 2 + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, hs, ht]
    nlinarith [p2, p3, p4, hn1]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key
