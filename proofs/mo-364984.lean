import OMAStatements.S_mo_364984
import Mathlib

open OMA.S_mo_364984

theorem OMA.solution : type_of% @OMA.S_mo_364984.main := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring
