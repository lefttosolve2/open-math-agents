import OMAStatements.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨by norm_num, fun a b _ hb => ?_, fun a b ha _ hodd => ?_⟩
  · rw [one_pow, zero_pow (by omega)]
    norm_num
  · rw [zero_pow (by omega), hodd.neg_one_pow]
    norm_num
