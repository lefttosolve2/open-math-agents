import OMAStatements.S_mo_454621
import Mathlib

-- With s = sqrt 2 (1 < s < 2, s^2 = 2): t = s - 1 satisfies t*(2+t) = s^2 - 1 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < Real.sqrt 2 - 1
    linarith
  · show Real.sqrt 2 - 1 < 1
    linarith
  · show Real.sqrt 2 - 1 = 1 / (2 + (Real.sqrt 2 - 1))
    rw [eq_div_iff (by linarith)]
    nlinarith
  · show 1 + (Real.sqrt 2 - 1) = Real.sqrt 2
    ring
