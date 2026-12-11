import OMAStatements.S_mo_284862

theorem OMA.solution : type_of% @OMA.S_mo_284862.main := fun k _ _ _ X G _ h =>
  Set.eq_empty_of_forall_notMem fun p hp => let ⟨q, hq⟩ := exists_ne p; let ⟨g, e⟩ := h p q; hq (e.symm.trans (hp g.1))
