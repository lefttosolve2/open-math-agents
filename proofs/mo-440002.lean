import OMAStatements.S_mo_440002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440002.main := by
  intro a t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a, t] <;> decide
