import OMAStatements.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a b ha hb
    simp [zero_pow (show b ≠ 0 by omega)]
  · intro a b ha hb odd
    simp [zero_pow (show a ≠ 0 by omega), odd.neg_one_pow]
