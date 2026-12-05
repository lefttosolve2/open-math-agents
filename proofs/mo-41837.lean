import OMAStatements.S_mo_41837
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have h1 := h 1 2 1 [] 2 (by decide) (by decide) (by decide)
  omega
