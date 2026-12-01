import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  rw [Multiset.map_id']
  constructor
  · intro h
    rw [← Finset.val_inj, Finset.image_val, ← h, Multiset.dedup_eq_self.mpr S.nodup]
  · intro h
    have := congrArg Finset.val h
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr (S.nodup.map π.injective)] at this
    exact this.symm
