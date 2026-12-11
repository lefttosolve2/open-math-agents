import OMAStatements.S_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hd : 0 < 2*t^2+3 := by positivity
  have hn : 0 < t^2+1 := by positivity
  have h1 : 0 < (t^2+1)/(2*t^2+3) := div_pos hn hd
  have h2 : (t^2+1)/(2*t^2+3) < 1 := by
    rw [div_lt_one hd]
    nlinarith [sq_nonneg t]
  refine ⟨h1, h2, fun z hz => ?_⟩
  rw [hz] at h1 h2
  norm_cast at h1 h2
  omega
