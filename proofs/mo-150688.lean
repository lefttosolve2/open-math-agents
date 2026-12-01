import OMAStatements.S_mo_150688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150688.main := by
  intro n c
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro i h
    rfl
  · simp