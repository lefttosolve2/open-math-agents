import OMAStatements.S_mo_404703

/-! A divisor larger in absolute value than a nonzero number does not divide it, and
`|p| < p ^ 2 + 1` for every integer `p`. -/

theorem OMA.solution : type_of% @OMA.S_mo_404703.main := fun p =>
  ⟨fun h => Int.eq_zero_of_abs_lt_dvd h
    (abs_lt.mpr ⟨by nlinarith [sq_nonneg (p + 1)], by nlinarith [sq_nonneg (p - 1)]⟩),
    by rintro rfl; simp⟩
