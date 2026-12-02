import OMAStatements.S_mo_157564

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  exact ⟨σ.summable_iff.mpr h.of_norm, σ.tsum_eq a⟩
