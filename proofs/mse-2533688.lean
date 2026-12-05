import OMAStatements.S_mse_2533688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2533688.main := by
  intro r h0 h1 n
  have hN : (0:ℝ) < 2 ^ n := by positivity
  have step1 : (1 + r / 2 ^ n) ^ (2 ^ n) ≤ Real.exp r := by
    calc (1 + r / 2 ^ n) ^ (2 ^ n) ≤ (Real.exp (r / 2 ^ n)) ^ (2 ^ n) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (r / 2 ^ n)]) _
      _ = Real.exp r := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  have step2 : Real.exp r < 1 / (1 - r) := by
    rw [lt_div_iff₀ (by linarith)]
    have h3 := Real.add_one_lt_exp (neg_ne_zero.2 h0.ne')
    have e : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos r]
  exact lt_of_le_of_lt step1 step2
