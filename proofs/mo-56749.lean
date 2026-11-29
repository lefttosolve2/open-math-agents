import OMAStatements.S_mo_56749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    omega
  · intro h
    exact ⟨min t m, t - min t m, by omega, by omega, by omega⟩
