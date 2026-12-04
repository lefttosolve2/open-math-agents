import OMAStatements.S_mo_236687

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz hg
    apply mul_right_cancel₀ hz
    simpa using hg
  · exact ⟨-1, by norm_num⟩
  · intro x y v w
    convert ((((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).mul_const v)).pow 2).add
      (((hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id 0).mul_const w)).pow 2)).div_const 2 using 1
    all_goals try rfl
    all_goals simp only [Pi.add_apply, Pi.mul_apply, id_eq, zero_mul, mul_zero, add_zero, one_mul]
    all_goals ring