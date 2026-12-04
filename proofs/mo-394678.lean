import OMAStatements.S_mo_394678

theorem OMA.solution : type_of% @OMA.S_mo_394678.main := by
  intro x q φ hq hqx hφ
  have hx := Real.log_pos (hq.trans hqx)
  have h := Real.log_lt_log (by linarith : 0 < q) hqx
  rw [Real.log_div (by linarith) (by linarith), one_sub_div hx.ne']
  field_simp [hφ, hx.ne', sub_ne_zero.mpr h.ne'] <;> ring
