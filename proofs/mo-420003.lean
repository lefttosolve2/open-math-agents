import OMAStatements.S_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  obtain ⟨v,hv,hne⟩ := F.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by simp))
  exact ⟨v,hne,hv⟩
