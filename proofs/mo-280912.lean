import OMAStatements.S_mo_280912

open OMA.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> norm_num [p, q]
  all_goals norm_num [p, q, pm, qm, Fin.sum_univ_two]
