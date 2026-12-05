import OMAStatements.S_mo_145852

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  constructor
  · intro i
    rw [sub_add_cancel, one_div, inv_inv]
  · refine forall_congr' fun i => ?_
    rw [sub_nonneg, le_div_iff₀ (hx i), one_mul]
