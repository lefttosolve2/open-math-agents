import OMAStatements.S_mse_582459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_582459.main := by
  intro n hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hne : (n:ℝ) ≠ 0 := hn0.ne'
  have step1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  linarith
