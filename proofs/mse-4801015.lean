import OMAStatements.S_mse_4801015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4801015.main := by
  intro n hn
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
    _ < 3 := by linarith [Real.exp_one_lt_d9]
