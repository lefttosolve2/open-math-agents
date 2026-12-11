import OMAStatements.S_mo_407341

open OMA.S_mo_407341
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_407341.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [S, Matrix.det_fin_two, Complex.I_mul_I]
  · simp [T, Matrix.det_fin_two, Complex.I_mul_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, mul_left_comm Complex.I a, Complex.I_mul_I, mul_assoc]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Complex.I_mul_I]
  · rw [S, T, Matrix.mul_fin_two]
    simp [mul_assoc, Complex.I_mul_I]
