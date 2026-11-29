import OMAStatements.S_mo_255022
import Mathlib

open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold S
  rw [show p + q * y * x - x = p + q * x * y - x by ring,
    show p + q * y * x - y = p + q * x * y - y by ring]
  field_simp
