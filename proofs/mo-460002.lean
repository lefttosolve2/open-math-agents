import OMAStatements.S_mo_460002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460002.main := by
  intro p n _ v w
  exact ⟨Matrix.circulant_mul v w, Matrix.circulant_mul_comm v w⟩
