import OMAStatements.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main :=
  ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => by simpa using (hasDerivAt_neg' t).exp,
    fun t ht => ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩⟩
