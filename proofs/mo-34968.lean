import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨fun E _ _ x y h => ?_, ⟨1, -1, by norm_num, by norm_num⟩⟩
  have h1 := norm_sub_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ + ‖y‖ - 2)]
