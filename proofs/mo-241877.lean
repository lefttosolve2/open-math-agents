import OMAStatements.S_mo_241877
import Mathlib

open OMA.S_mo_241877

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M inst d hd
  constructor
  · intro x
    rcases x with ⟨a, b⟩
    simp [coneD, hd]
  constructor
  · intro x
    rcases x with ⟨a, b⟩
    simp [coneD, coneH, hd]
  · intro x
    simp [coneD]
