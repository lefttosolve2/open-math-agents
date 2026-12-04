import OMAStatements.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hqL hJ v hv
  by_contra h
  have h1 : q v = 0 := by linarith [hq v, hq (J v)]
  have h2 : q (J v) = 0 := by linarith [hq v, hq (J v)]
  exact hv (hJ v ((hqL v).1 h1) ((hqL _).1 h2))
