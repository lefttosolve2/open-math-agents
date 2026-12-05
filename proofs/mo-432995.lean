import OMAStatements.S_mo_432995

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  constructor
  · intro x y hpar hne
    rcases hpar with ⟨k, hk⟩
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    all_goals simp_all only [abs_of_nonpos, abs_of_nonneg] <;> omega
  · norm_num