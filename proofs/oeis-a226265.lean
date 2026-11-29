import OMAStatements.S_oeis_a226265

open OMA.S_oeis_a226265 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226265.main := by
  have g (n : ℕ) : gaussian n = 2 ^ (n + 1) - 1 := by
    induction n with
    | zero => norm_num [gaussian]
    | succ n ih =>
      have h := one_lt_pow₀ (one_lt_two (α := ℚ)) n.succ_ne_zero
      have s i : factor (n + 1) (i + 1) = factor n i := by
        simp only [factor, pow_succ, ← sub_mul]
        exact mul_div_mul_right _ _ two_ne_zero
      rw [gaussian, Finset.prod_range_succ']
      simp only [s]
      show gaussian n * _ = _
      rw [ih, factor]
      field_simp [(sub_pos.2 h).ne']
  intro n _
  rw [count, g]
  ring
