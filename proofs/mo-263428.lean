import OMAStatements.S_mo_263428

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  convert h using 1
  ext n
  simp [Stirling.stirlingSeq]
