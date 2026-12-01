import OMAStatements.S_mo_255310

open PowerSeries OMA.S_mo_255310

theorem OMA.solution : type_of% @OMA.S_mo_255310.main := by
  rw [sub_mul, sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp [fibSeries]
  | succ n =>
    cases n with
    | zero =>
      simp [fibSeries, coeff_X_pow_mul']
    | succ n =>
      have h : n + 2 ≠ 1 := by omega
      change coeff (n + 2) (fibSeries - X * fibSeries - X ^ 2 * fibSeries) = _
      simp only [map_sub, coeff_succ_X_mul, coeff_X_pow_mul, coeff_X, if_neg h,
        fibSeries, coeff_mk, Nat.fib_add_two, Nat.cast_add]
      ring
