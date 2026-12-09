import OMAStatements.S_mse_158628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_158628.main := by
  intro a b ha0 ha1 hb0 hb1 hab
  have h2 : (2 : ℝ) ^ a ≤ 1 + a := by
    have hc := convexOn_exp.2 (Set.mem_univ (Real.log 2)) (Set.mem_univ (0 : ℝ)) ha0.le (by linarith : (0 : ℝ) ≤ 1 - a) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    rw [Real.exp_log (by norm_num)] at hc
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    linarith
  have h3 : (3 : ℝ) ^ b ≤ 1 + 2 * b := by
    have hc := convexOn_exp.2 (Set.mem_univ (Real.log 3)) (Set.mem_univ (0 : ℝ)) hb0.le (by linarith : (0 : ℝ) ≤ 1 - b) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    rw [Real.exp_log (by norm_num)] at hc
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    linarith
  linarith
