import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _
  constructor
  · have hlinear : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-b)
    simpa only [mul_comm (Real.exp (-b * t)) (-b)] using hlinear.exp
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel_right₀ _ ht]
