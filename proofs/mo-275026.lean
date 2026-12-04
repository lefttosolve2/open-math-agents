import OMAStatements.S_mo_275026

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  refine ⟨fun u hu0 hu1 => ?_, ?_⟩
  · rw [integral_id]
    nlinarith [sq_nonneg (u - 1/3)]
  · rw [integral_id]
    norm_num
