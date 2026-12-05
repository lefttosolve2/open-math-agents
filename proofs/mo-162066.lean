import OMAStatements.S_mo_162066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  intro p q P Q h
  obtain ⟨A, B, rfl, rfl⟩ := h
  exact Matrix.trace_mul_comm A B
