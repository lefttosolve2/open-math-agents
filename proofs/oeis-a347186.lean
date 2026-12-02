import OMAStatements.S_oeis_a347186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a347186.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_oeis_a347186.a, OMA.S_oeis_a347186.terms]
