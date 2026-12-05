import OMAStatements.S_mo_447673

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  constructor
  · intro h
    have hsqrt : Real.sqrt (x - a) = 0 := (mul_eq_zero.mp h).resolve_left hk
    have hsq : Real.sqrt (x - a) ^ 2 = x - a := Real.sq_sqrt (sub_nonneg.mpr hax)
    rw [hsqrt] at hsq
    norm_num at hsq
    linarith
  · intro h
    subst h
    simp
