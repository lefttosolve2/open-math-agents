import OMAStatements.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  constructor
  · apply tsum_congr
    intro n
    apply tsum_congr
    intro m
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · constructor
    · apply tsum_congr
      intro n
      apply tsum_congr
      intro m
      simp
    · constructor
      · apply tsum_congr
        intro n
        apply tsum_congr
        intro m
        rw [mul_add, Real.cos_add_int_mul_two_pi]
      · apply tsum_congr
        intro n
        apply tsum_congr
        intro m
        simp