import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
  · refine ⟨1, -1, by norm_num, by norm_num⟩
