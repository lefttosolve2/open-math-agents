import OMAStatements.S_mo_34968
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨?_, ⟨1, -1, by norm_num⟩⟩
  intro E _ _ x y h
  have h1 := norm_sub_sq_real x y
  have h2 := norm_add_sq_real x y
  have h3 : ‖x - y‖ ^ 2 ≤ 2 ^ 2 := by
    have := sq_nonneg ‖x + y‖
    linarith
  exact abs_le_of_sq_le_sq' h3 (by norm_num) |>.2
