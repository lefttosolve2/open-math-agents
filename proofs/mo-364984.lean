import OMAStatements.S_mo_364984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364984.main := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z, by linarith, by linarith, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring
