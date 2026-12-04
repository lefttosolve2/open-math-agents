import OMAStatements.S_mo_111344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by

  intro n A
  have h : (A.transpose * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; ring
  exact ⟨h, by rw [h]; simp⟩
