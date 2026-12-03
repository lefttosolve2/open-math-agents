import OMAStatements.S_mse_2958501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2958501.main := by
  intro u v hu hv
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hu' : u = (1 + Real.sqrt 5) / 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show u ^ 3 = ((1 + Real.sqrt 5) / 2) ^ 3
    rw [hu]
    linear_combination (-(Real.sqrt 5 + 3) / 8) * h5
  have hv' : v = (Real.sqrt 5 - 1) / 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show v ^ 3 = ((Real.sqrt 5 - 1) / 2) ^ 3
    rw [hv]
    linear_combination (-(Real.sqrt 5 - 3) / 8) * h5
  have hs : u + v = Real.sqrt 5 := by
    rw [hu', hv']
    ring
  rw [hs]
  simpa using Nat.prime_five.irrational_sqrt
