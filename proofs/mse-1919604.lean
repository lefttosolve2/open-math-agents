import OMAStatements.S_mse_1919604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1919604.main := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have h13 := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hp : Real.sqrt 15 * Real.sqrt 3 < Real.sqrt 5 * Real.sqrt 13 := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [hp, h5, h3, h15, h13, Real.sqrt_nonneg 5, Real.sqrt_nonneg 3, Real.sqrt_nonneg 15, Real.sqrt_nonneg 13,
    add_nonneg (add_nonneg (Real.sqrt_nonneg 5) (Real.sqrt_nonneg 13)) (add_nonneg (Real.sqrt_nonneg 15) (Real.sqrt_nonneg 3))]
