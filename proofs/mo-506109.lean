import OMAStatements.S_mo_506109

open OMA.S_mo_506109

theorem OMA.solution : type_of% @OMA.S_mo_506109.main := fun u hu hu1 => by
  have h := Real.log_ne_zero_of_pos_of_ne_one hu hu1
  have hd : HasDerivAt P _ (u ^ 2) :=
    (hasDerivAt_const _ (1 : ℝ)).div (Real.hasDerivAt_log (by positivity)) (by simp [Real.log_pow, h])
  rw [hd.deriv]
  simp [P, Real.log_pow]
  field_simp
