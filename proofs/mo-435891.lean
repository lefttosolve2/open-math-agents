import OMAStatements.S_mo_435891

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]
      rcases n with _ | n
      · simp
      · rw [coeff_succ_X_mul]
        simp [Nat.factorial_succ]
        push_cast
        ring
  · ext n
    rcases n with _ | n
    · simp
    · rw [mul_assoc, two_mul, map_add, coeff_succ_X_mul, coeff_rescale, map_sub, coeff_mk,
        coeff_mk, coeff_one]
      simp only [Nat.succ_ne_zero, if_false, sub_zero]
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_mul,
        show (4 : ℚ) = 2 ^ 2 by norm_num]
      ring
