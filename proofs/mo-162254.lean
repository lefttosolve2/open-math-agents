import OMAStatements.S_mo_162254

open OMA.S_mo_162254 in
theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · simp [Fin.sum_univ_two, jumpX]
  · fin_cases i <;> norm_num [jumpK₁, jumpK₂, terminalV₁, terminalV₂, jumpX]
  · simp [Fin.sum_univ_two, terminalV₁, jumpK₁, jumpX]
    norm_num
  · simp [Fin.sum_univ_two, terminalV₂, jumpK₂, jumpX]
    norm_num
  · fin_cases i <;> norm_num [jumpK₁, jumpK₂, terminalV₁, terminalV₂, jumpX]
