import OMAStatements.S_mo_46714

theorem OMA.solution : type_of% @OMA.S_mo_46714.main := fun G _ p hp =>
  ⟨fun h N hN hf => let ⟨P, _, ⟨k, hk⟩, hPN⟩ := h N hN hf
    ((Nat.dvd_prime_pow hp).1 ((Subgroup.index_dvd_of_le hPN).trans hk.dvd)).imp fun _ => And.right,
   fun h N hN hf => ⟨N, hN, h N hN hf, le_rfl⟩⟩
