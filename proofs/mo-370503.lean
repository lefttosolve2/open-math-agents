import OMAStatements.S_mo_370503
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro H
  have := H 0 0 (Or.inr (Or.inl rfl)) 1 1
  simp [OMA.S_mo_370503.f] at this
