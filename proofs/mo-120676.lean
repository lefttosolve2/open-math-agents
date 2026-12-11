import OMAStatements.S_mo_120676

theorem OMA.solution : type_of% @OMA.S_mo_120676.main := fun d p A ε hd he hp ha =>
  (by ring : 4 * ε / Real.pi * A = ε * (4 / Real.pi * A)).trans_le
    ((mul_le_mul_of_nonneg_left ha he).trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hp)]))
