import OMAStatements.S_mo_280601

open OMA.S_mo_280601 in
theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs h
  have hn := hs.ne'
  constructor
  · intro i
    fin_cases i <;> norm_num [p, Fin.sum_univ_three, Matrix.cons_val_two] <;>
      field_simp <;> nlinarith
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp at hne
    all_goals norm_num [p, Fin.sum_univ_three, Matrix.cons_val_two]
    all_goals field_simp <;> nlinarith
