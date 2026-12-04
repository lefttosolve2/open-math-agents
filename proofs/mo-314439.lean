import OMAStatements.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    change d p x < r / B at hx
    change d' p x < r
    exact (h p x).2.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hx)
  · intro x hx
    change d' p x < r at hx
    change d p x < r / A
    exact (lt_div_iff₀ hA).mpr (by simpa only [mul_comm] using (h p x).1.trans_lt hx)
