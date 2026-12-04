import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  rw [Multiset.map_id', ← Finset.image_val_of_injOn π.injective.injOn]
  constructor
  · intro h
    exact Finset.val_injective h.symm
  · intro h
    rw [h]
