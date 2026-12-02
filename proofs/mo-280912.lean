import OMAStatements.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> norm_num [OMA.S_mo_280912.p, OMA.S_mo_280912.q]
  all_goals
    norm_num [OMA.S_mo_280912.p, OMA.S_mo_280912.q, OMA.S_mo_280912.pm,
      OMA.S_mo_280912.qm, Fin.sum_univ_two]
