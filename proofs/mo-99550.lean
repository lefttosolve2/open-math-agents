import OMAStatements.S_mo_99550

open OMA.S_mo_99550

theorem OMA.solution : type_of% @OMA.S_mo_99550.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp1 hp2 hq1 hq2
    omega
  · decide
  · simp [omegaOne]
  · simp [omegaOne, dimB2]
    norm_num
  · simp [dimB2]
    norm_num
