import OMAStatements.S_mse_2881657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2881657.main := by
  intro u v hu hv
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hu' : u = 2 + Real.sqrt 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show u ^ 3 = (2 + Real.sqrt 2) ^ 3
    rw [hu]
    linear_combination (-(Real.sqrt 2 + 6)) * h2
  have hv' : v = 2 - Real.sqrt 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show v ^ 3 = (2 - Real.sqrt 2) ^ 3
    rw [hv]
    linear_combination (Real.sqrt 2 - 6) * h2
  linarith
