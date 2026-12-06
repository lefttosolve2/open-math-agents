import OMAStatements.S_mo_324387
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  unfold OMA.S_mo_324387.W OMA.S_mo_324387.E OMA.S_mo_324387.Xcoord OMA.S_mo_324387.Ycoord OMA.S_mo_324387.Ucoord OMA.S_mo_324387.Vcoord
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
