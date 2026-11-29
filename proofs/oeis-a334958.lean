import OMAStatements.S_oeis_a334958

open scoped BigOperators
open OMA.S_oeis_a334958

private theorem cast_b (n : ℕ) : (b n : ℚ) = (n.factorial : ℚ) * alternatingHarmonic n := by
  simp only [b, alternatingHarmonic, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hdvd : i + 1 ∣ n.factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  rw [Nat.cast_div hdvd (by positivity : ((i + 1 : ℕ) : ℚ) ≠ 0)]
  ring

private theorem b_succ (n : ℕ) :
    b (n + 1) = ((n : ℤ) + 1) * b n + (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_b, cast_b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hsum : alternatingHarmonic (n + 1) = alternatingHarmonic n + (-1 : ℚ) ^ n / (n + 1 : ℕ) :=
    Finset.sum_range_succ ..
  rw [hsum, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem gcd_factorial (n : ℕ) :
    a n = Int.gcd (b n) (n.factorial : ℤ) := by
  rw [a, b_succ, Int.gcd_mul_right_add_right]
  simp [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_pow]

private theorem gcd_of_reduced_harmonic (n : ℕ) :
    ∃ c : ℕ, n.factorial = (alternatingHarmonic n).den * c ∧ a n = c := by
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfInt : (n.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hr : alternatingHarmonic n = Rat.divInt (b n) (n.factorial : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hf, cast_b, mul_comm]
  obtain ⟨c, hb, hc⟩ := Rat.num_den_mk hfInt hr
  have hfact := congrArg Int.natAbs hc
  simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm c.natAbs] at hfact
  refine ⟨c.natAbs, hfact, ?_⟩
  rw [gcd_factorial, hb, hc, Int.gcd_mul_left, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  have hcop : (alternatingHarmonic n).num.natAbs.gcd (alternatingHarmonic n).den = 1 :=
    (alternatingHarmonic n).reduced
  rw [hcop, Nat.mul_one]

private theorem min_valuation_eq_neg_den {p : ℕ} (hp : p.Prime) (q : ℚ) :
    min 0 (padicValRat p q) = -(padicValNat p q.den : ℤ) := by
  by_cases hd : p ∣ q.den
  · have hn : ¬(p : ℤ) ∣ q.num := by
      intro hn
      have h := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hn) hd
      exact hp.ne_one (Nat.dvd_one.mp (q.reduced ▸ h))
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hn, Int.natCast_zero, zero_sub]
    exact min_eq_right (by omega)
  · rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hd, Int.natCast_zero, sub_zero]
    exact min_eq_left (by positivity)

private theorem den_prime_product {n d : ℕ} (hne : d ≠ 0) (hd : d ∣ n.factorial) :
    (∏ p ∈ primesUpTo n, (p : ℚ) ^ padicValNat p d) = (d : ℚ) := by
  have hsubset : d.primeFactors ⊆ primesUpTo n := by
    intro p hp
    obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range_succ_iff.mpr (hp'.dvd_factorial.mp (hpd.trans hd)), hp'⟩
  rw [← Finset.prod_subset hsubset]
  · have hprod : ∏ p ∈ d.primeFactors, p ^ padicValNat p d = d := by
      calc
        _ = d.factorization.prod (· ^ ·) := by
          rw [Nat.prod_factorization_eq_prod_primeFactors]
          apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.factorization_def d (Nat.prime_of_mem_primeFactors hp)]
        _ = d := Nat.prod_factorization_pow_eq_self hne
    exact_mod_cast hprod
  · intro p hp hnot
    have hprime := (Finset.mem_filter.mp hp).2
    have hndvd : ¬p ∣ d := fun h => hnot (Nat.mem_primeFactors.mpr ⟨hprime, h, hne⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd, pow_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a334958.main := by
  intro n _
  obtain ⟨c, hc, ha⟩ := gcd_of_reduced_harmonic n
  have hden : ((alternatingHarmonic n).den : ℚ) ≠ 0 := by
    exact_mod_cast (alternatingHarmonic n).den_ne_zero
  have hprod := den_prime_product (n := n) (alternatingHarmonic n).den_ne_zero ⟨c, hc⟩
  have hval : (∏ p ∈ primesUpTo n, (p : ℚ) ^ min 0 (padicValRat p (alternatingHarmonic n))) =
      ∏ p ∈ primesUpTo n, ((p : ℚ) ^ padicValNat p (alternatingHarmonic n).den)⁻¹ := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [min_valuation_eq_neg_den (Finset.mem_filter.mp hp).2, zpow_neg, zpow_natCast]
  rw [hval, Finset.prod_inv_distrib, hprod, ha, hc, Nat.cast_mul, mul_comm]
  simp [hden, mul_comm]
