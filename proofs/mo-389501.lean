import OMAStatements.S_mo_389501

open OMA.S_mo_389501

theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  dsimp only
  simp [om, qmul, qc, qa, qs]; norm_num
