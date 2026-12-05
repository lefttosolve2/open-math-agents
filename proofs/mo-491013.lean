import OMAStatements.S_mo_491013
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have h1 : LinearIndependent ℚ (OMA.S_mo_491013.P 0 1) := (h 0 1 le_rfl).mpr (Nat.zero_le 1)
  refine h1.ne_zero 1 ?_
  ext f g
  exact (f 0).elim0
