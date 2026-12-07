import OMAStatements.S_mo_394678

theorem OMA.solution : type_of% @OMA.S_mo_394678.main := fun x q φ hq hqx hφ => by
  have := (Real.log_pos (hq.trans hqx)).ne'
  have := (sub_pos.2 (Real.log_lt_log (by linarith) hqx)).ne'
  rw [Real.log_div (by linarith) (by linarith)]
  field_simp
