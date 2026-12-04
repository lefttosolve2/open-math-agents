import OMAStatements.S_mse_2387278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2387278.main := by
  intro a b hab x h
  have ha : a ^ 4 ≤ 0 := by nlinarith [sq_nonneg (x - 2 * a * b), sq_nonneg (b ^ 2)]
  have hb : b ^ 4 ≤ 0 := by nlinarith [sq_nonneg (x - 2 * a * b), sq_nonneg (a ^ 2)]
  have ha0 : a ^ 4 = 0 := le_antisymm ha (by positivity)
  have hb0 : b ^ 4 = 0 := le_antisymm hb (by positivity)
  rcases hab with h1 | h1
  · exact h1 ((pow_eq_zero_iff (by norm_num)).mp ha0)
  · exact h1 ((pow_eq_zero_iff (by norm_num)).mp hb0)
