import OMAReductions.R_oeis_a081978_R1

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  unfold OMA.R_oeis_a081978_R1.H1
  intro j hj1 hj2
  interval_cases j
  -- j = 2 : tri 3 = 6 = 2 * 3, 4 divisors
  · refine ⟨3, by norm_num, ?_⟩
    first
      | decide +kernel
      | decide
  -- j = 3 : tri 7 = 28 = 2^2 * 7, 6 divisors
  · refine ⟨7, by norm_num, ?_⟩
    first
      | decide +kernel
      | decide
  -- j = 4 : tri 11 = 66 = 2 * 3 * 11, 8 divisors
  · refine ⟨11, by norm_num, ?_⟩
    first
      | decide +kernel
      | decide
  -- j = 5 : tri 31 = 496 = 16 * 31, 5 * 2 = 10 divisors
  · refine ⟨31, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 31 = 16 * 31 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
  -- j = 6 : tri 23 = 276 = 4 * 69, 3 * 4 = 12 divisors
  · refine ⟨23, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 23 = 4 * 69 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
  -- j = 7 : tri 127 = 8128 = 64 * 127, 7 * 2 = 14 divisors
  · refine ⟨127, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 127 = 64 * 127 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
  -- j = 8 : tri 15 = 120 = 8 * 15, 4 * 4 = 16 divisors
  · refine ⟨15, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 15 = 8 * 15 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
  -- j = 9 : tri 24 = 300 = 12 * 25, 6 * 3 = 18 divisors
  · refine ⟨24, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 24 = 12 * 25 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
  -- j = 10 : tri 32 = 528 = 16 * 33, 5 * 4 = 20 divisors
  · refine ⟨32, by norm_num, ?_⟩
    have h : OMA.S_oeis_a081978.tri 32 = 16 * 33 := by
      first
        | rfl
        | decide
        | norm_num [OMA.S_oeis_a081978.tri]
    first
      | (rw [h, Nat.Coprime.card_divisors_mul] <;> decide +kernel)
      | (rw [h, ← ArithmeticFunction.sigma_zero_apply,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime,
            ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] <;>
          decide +kernel)
      | decide +kernel
