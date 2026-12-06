import OMAStatements.S_mse_2397368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2397368.main := by
  intro x hx
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hpos : (0 : ℝ) < x := by linarith
  have e1 : (x : ℝ) + 1 ≤ x * Real.exp (1 / x) := by
    have h0 := Real.add_one_le_exp (1 / (x : ℝ))
    have hm := mul_le_mul_of_nonneg_left h0 hpos.le
    rw [mul_add, mul_one_div_cancel hpos.ne', mul_one] at hm
    linarith
  have h1 : ((x : ℝ) + 1) ^ x ≤ Real.exp 1 * (x : ℝ) ^ x := by
    calc ((x : ℝ) + 1) ^ x ≤ ((x : ℝ) * Real.exp (1 / x)) ^ x := pow_le_pow_left₀ (by positivity) e1 x
      _ = Real.exp 1 * (x : ℝ) ^ x := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hpos.ne']
        ring
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have h2 : ((x : ℝ) + 1) ^ x ≤ (x : ℝ) ^ (x + 1) := by
    rw [pow_succ]
    calc ((x : ℝ) + 1) ^ x ≤ Real.exp 1 * (x : ℝ) ^ x := h1
      _ ≤ (x : ℝ) * (x : ℝ) ^ x := by gcongr
      _ = (x : ℝ) ^ x * x := mul_comm _ _
  exact_mod_cast h2
