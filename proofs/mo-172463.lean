import OMAStatements.S_mo_172463

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  constructor
  · intro a
    dsimp only
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two] <;> ring
  · have hc : ContinuousAt (fun a : ℝ => (a / (1 + a^2))^2) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto