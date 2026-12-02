import OMAStatements.S_mo_406751

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have himg : (S.image π).val = S.val.map π := by
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr (S.nodup.map π.injective)]
  rw [Multiset.map_id', ← himg, Finset.val_inj, eq_comm]
