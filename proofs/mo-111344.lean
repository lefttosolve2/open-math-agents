import OMAStatements.S_mo_111344
import Mathlib

open OMA.S_mo_111344


theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  have e : Matrix.det (A.transpose * A) = (Matrix.det A)^2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  exact ⟨e, by rw [e]; exact pow_ne_zero_iff two_ne_zero⟩
