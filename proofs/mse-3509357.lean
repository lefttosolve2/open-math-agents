import OMAStatements.S_mse_3509357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3509357.main := by
  intro u v hu hv
  have h13 := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have e : Real.sqrt 325 = 5 * Real.sqrt 13 := by
    rw [show (325 : ℝ) = 5 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e] at hu hv
  have hu' : u = (3 + Real.sqrt 13) / 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show u ^ 3 = ((3 + Real.sqrt 13) / 2) ^ 3
    rw [hu]
    linear_combination (-(Real.sqrt 13 + 9) / 8) * h13
  have hv' : v = (3 - Real.sqrt 13) / 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show v ^ 3 = ((3 - Real.sqrt 13) / 2) ^ 3
    rw [hv]
    linear_combination ((Real.sqrt 13 - 9) / 8) * h13
  linarith
