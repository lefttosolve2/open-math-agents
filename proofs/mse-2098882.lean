import OMAStatements.S_mse_2098882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2098882.main := by
  intro k x hk hx
  have ht : (k : ℝ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') hx
  have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr ht)
  have h2 : Real.exp (-((k : ℝ) * x)) * Real.exp ((k : ℝ) * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := Real.exp_pos ((k : ℝ) * x)
  nlinarith [mul_lt_mul_of_pos_right h1 h3]
