import OMAStatements.S_mo_364769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364769.main := by
  intro B P Q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [B, P, Q, Matrix.mul_fin_two, Matrix.one_fin_two] <;> decide
