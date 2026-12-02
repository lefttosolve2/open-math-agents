import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k _ hk x
  constructor
  · intro h
    simpa only [Algebra.trace_self_apply] using h.1
  · rintro rfl
    simp [Nat.ne_of_gt hk]
