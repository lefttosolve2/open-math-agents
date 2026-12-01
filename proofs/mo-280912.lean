import OMAStatements.S_mo_280912

open OMA.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  constructor
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [p, q]
  · norm_num [p, q, pm, qm, Fin.sum_univ_two]