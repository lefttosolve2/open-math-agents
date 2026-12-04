import OMAStatements.S_mo_355437

-- Problem: mo-355437
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  exact ⟨mul_neg_of_pos_of_neg hh (Real.log_neg (div_pos hh (hh.trans hn)) ((div_lt_one (hh.trans hn)).2 hn)), MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)⟩
