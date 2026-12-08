import OMAStatements.S_mse_52090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_52090.main := by
  intro x hx
  constructor
  · intro h
    have hu := Real.sqrt_nonneg (x - 3)
    have hv := Real.sqrt_nonneg (6 * x - 17)
    have hu2 := Real.sq_sqrt (show (0 : ℝ) ≤ x - 3 by linarith)
    have hv2 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 * x - 17 by linarith)
    generalize Real.sqrt (x - 3) = u at hu hu2 h
    generalize Real.sqrt (6 * x - 17) = v at hv hv2 h
    have hv' : v = 4 * u - 3 := by linarith
    have hq : (u - 2) * (5 * u - 2) = 0 := by
      have h4 : (4 * u - 3) ^ 2 = 6 * u ^ 2 + 1 := by
        rw [← hv']
        linarith
      linear_combination h4 / 2
    rcases mul_eq_zero.mp hq with h1 | h1
    · have hu' : u = 2 := by linarith
      rw [hu'] at hu2
      linarith
    · have hu' : u = 2 / 5 := by linarith
      rw [hu'] at hv'
      linarith
  · intro h
    subst h
    rw [show (7 : ℝ) - 3 = 2 ^ 2 by norm_num, show 6 * (7 : ℝ) - 17 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
