import OMAStatements.S_mo_406751

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := fun n π S => by
  rw [Multiset.map_id', ← Equiv.coe_toEmbedding, ← Finset.map_val, ← Finset.map_eq_image, Finset.val_inj, eq_comm]
