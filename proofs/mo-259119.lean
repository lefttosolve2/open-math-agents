import OMAStatements.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply tsum_congr
    intro n
    apply tsum_congr
    intro m
    simp only [mul_add, Real.cos_add_int_mul_two_pi, mul_neg, Real.cos_neg]
