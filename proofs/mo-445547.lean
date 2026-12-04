import OMAStatements.S_mo_445547
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  have hdet : (Matrix.vandermonde t).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ht
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
