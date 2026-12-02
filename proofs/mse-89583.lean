import OMAStatements.S_mse_89583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_89583.main := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / (n : ℝ)) ^ n := by gcongr
  have h3 : Real.exp (1 / (n : ℝ)) ^ n = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h5 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
