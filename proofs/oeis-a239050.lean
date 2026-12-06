import OMAStatements.S_oeis_a239050

-- Write n = 3^e * m with 3 not dividing m; sigma is multiplicative and sigma(3^e) is a geometric sum.
open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a239050.main := by
  intro n hn
  obtain ⟨_ | e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide) <;>
    simp only [OMA.S_oeis_a239050.a, ← mul_assoc, ← pow_succ', isMultiplicative_sigma.map_mul_of_coprime,
      (Nat.prime_three.coprime_iff_not_dvd.2 hm).pow_left, sigma_one_apply_prime_pow Nat.prime_three,
      geom_sum_succ] <;> simp [hm, Nat.prime_three.dvd_mul]
  omega
