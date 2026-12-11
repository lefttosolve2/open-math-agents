import OMAStatements.S_mo_279890

theorem OMA.solution : type_of% @OMA.S_mo_279890.main := by
  simp only [Nat.pred_iterate]; exact ⟨by omega, by omega, by simp⟩
