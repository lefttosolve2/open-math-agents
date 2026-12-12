import OMAStatements.S_mo_431405

open OMA.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b _ha hb
    rw [one_pow, zero_pow (by omega : b ≠ 0)]
    norm_num
  · intro a b ha _hb hodd
    rw [zero_pow (by omega : a ≠ 0), hodd.neg_one_pow]
    norm_num
