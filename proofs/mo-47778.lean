import OMAStatements.S_mo_47778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_47778.main := by
  intro f hf
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const,
    contDiff_const, ?_, ?_, ?_⟩ <;> simp
