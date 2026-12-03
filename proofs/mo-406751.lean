import OMAStatements.S_mo_406751

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have e : S.image π = S.map π.toEmbedding := by rw [Finset.map_eq_image]; rfl
  rw [Multiset.map_id', e, ← Finset.val_inj, Finset.map_val]
  exact eq_comm
