import OMAStatements.S_mo_421938

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  simp only
  refine ⟨by ring_nf, ?_⟩
  apply div_pos _ (Real.sqrt_pos.mpr (by positivity))
  rw [sub_pos, Real.exp_lt_exp]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith
