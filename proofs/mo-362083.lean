import OMAStatements.S_mo_362083

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  refine ⟨h, ?_, ?_⟩
  · rw [h]; norm_num
  · rw [h, ← Real.exp_add]
    norm_num
    intro h'
    have : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this
    linarith
