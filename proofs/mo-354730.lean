import OMAStatements.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s t; rw [neg_add, Real.exp_add]
  · intro t
    have h := ((hasDerivAt_id t).neg).exp
    convert h using 1 <;> (try rfl) <;> simp
  · intro t ht; refine ⟨Real.exp_pos _, ?_⟩
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)