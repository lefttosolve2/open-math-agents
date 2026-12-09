import OMAStatements.S_mo_34968

open OMA.S_mo_34968


theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by
      simpa [sub_eq_add_neg, norm_neg] using norm_add_le x (-y)
    have hsq : (‖x‖ + ‖y‖) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
  · refine ⟨1, -1, ?_, ?_⟩
    · norm_num
    · norm_num
