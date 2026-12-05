import OMAStatements.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hk htotal v hv
  have ha := hq v
  have hb := hq (J v)
  by_contra hn
  have ha0 : q v = 0 := by linarith
  have hb0 : q (J v) = 0 := by linarith
  exact hv (htotal v ((hk v).mp ha0) ((hk (J v)).mp hb0))