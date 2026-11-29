import OMAStatements.S_mo_172331
import Mathlib

open OMA.S_mo_172331

theorem OMA.solution : type_of% @OMA.S_mo_172331.main := by
  intro D M A R xs h
  exact h ⟨fun _ _ => True⟩ trivial
