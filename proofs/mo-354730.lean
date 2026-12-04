import OMAStatements.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [neg_zero] using Real.exp_zero
  · intro s t
    rw [neg_add, Real.exp_add]
  · intro t
    simpa only [Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' t).neg.exp
  · intro t ht
    refine ⟨Real.exp_pos (-t), ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_strictMono (neg_lt_zero.mpr ht)
