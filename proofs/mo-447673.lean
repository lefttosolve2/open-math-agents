import OMAStatements.S_mo_447673

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  have hsub : 0 ≤ x - a := sub_nonneg.mpr hax
  constructor
  · intro h
    have hsq : Real.sqrt (x - a) = 0 := (mul_eq_zero.mp h).resolve_left hk
    have h0 : x - a = 0 := (Real.sqrt_eq_zero hsub).mp hsq
    linarith
  · rintro rfl
    simp
