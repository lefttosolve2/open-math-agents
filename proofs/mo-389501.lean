import OMAStatements.S_mo_389501

theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  dsimp only
  intro h
  have he := congrArg (fun z : OMA.S_mo_389501.Q × OMA.S_mo_389501.Q => z.2.2.2.2) h
  norm_num [OMA.S_mo_389501.om, OMA.S_mo_389501.qmul, OMA.S_mo_389501.qa,
    OMA.S_mo_389501.qs, OMA.S_mo_389501.qc] at he
