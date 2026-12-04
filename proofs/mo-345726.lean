import OMAStatements.S_mo_345726
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  refine ⟨(1 + Real.sqrt 5) / 2, ⟨1/2, 1/2, by push_cast; ring⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
    · monicity!
    · simp <;> nlinarith
  · rw [hinv]
    refine ⟨X ^ 2 + X - 1, ?_, ?_⟩
    · monicity!
    · simp <;> nlinarith
  · linarith
  · linarith
