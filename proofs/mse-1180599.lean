import OMAStatements.S_mse_1180599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1180599.main := by
  intro u v hu hv
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h50 : Real.sqrt 50 = 5 * Real.sqrt 2 := by
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hu' : u ^ 3 = (1 + Real.sqrt 2) ^ 3 := by
    rw [hu, h50]
    linear_combination (-(3 + Real.sqrt 2)) * h2
  have hv' : v ^ 3 = (1 - Real.sqrt 2) ^ 3 := by
    rw [hv]
    linear_combination (Real.sqrt 2 - 3) * h2
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  rw [hodd.pow_inj] at hu' hv'
  rw [hu', hv']
  ring
