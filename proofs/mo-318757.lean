import OMAStatements.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hL hJ v hv
  by_contra! h
  have h₁ : q v = 0 := by linarith [hq v, hq (J v)]
  have h₂ : q (J v) = 0 := by linarith [hq v, hq (J v)]
  exact hv (hJ v ((hL v).mp h₁) ((hL (J v)).mp h₂))
