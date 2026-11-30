import OMAStatements.S_oeis_a388269

theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  have hτpos : ∀ k : ℕ, 0 < k → 0 < (Nat.divisors k).card := fun k hk =>
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
  constructor
  · rintro k ⟨hk, m, hm⟩ hodd
    refine ⟨hodd, ?_⟩
    have hτ := hτpos k hk
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm
        exact absurd hm (Nat.mul_ne_zero hk.ne' hτ.ne')
      · exact h
    have h' : ArithmeticFunction.sigma 1 k * m = (Nat.divisors k).card * k := by
      rw [← hm]; ring
    have heq : ((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ)
        = (((Nat.divisors k).card : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
      rw [div_eq_div_iff (by exact_mod_cast hk.ne') (by exact_mod_cast hmpos.ne')]
      push_cast
      exact_mod_cast h'
    show ((Nat.divisors k).card : ℤ) ≥ (((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ)).num
    rw [heq, ← Rat.divInt_eq_div]
    have hd := Rat.num_dvd ((Nat.divisors k).card : ℤ) (b := (m : ℤ)) (by exact_mod_cast hmpos.ne')
    exact Int.le_of_dvd (by exact_mod_cast hτ) hd
  · rintro k ⟨hk, m, hm⟩ hodd
    refine ⟨hodd, ?_⟩
    have heq : ((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ) = ((m : ℤ) : ℚ) := by
      rw [div_eq_iff (by exact_mod_cast hk.ne'), hm]
      push_cast
      ring
    show ((Nat.divisors k).card : ℤ) ≥ (((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ)).num
    rw [heq, Rat.num_intCast]
    have hle : ArithmeticFunction.sigma 1 k ≤ (Nat.divisors k).card * k := by
      rw [ArithmeticFunction.sigma_one_apply]
      calc ∑ d ∈ Nat.divisors k, d ≤ ∑ d ∈ Nat.divisors k, k :=
            Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
        _ = (Nat.divisors k).card * k := by rw [Finset.sum_const, smul_eq_mul]
    rw [hm, mul_comm k m] at hle
    have hmle : m ≤ (Nat.divisors k).card := Nat.le_of_mul_le_mul_right hle hk
    exact_mod_cast hmle
