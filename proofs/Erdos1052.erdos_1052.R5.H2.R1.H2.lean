import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1

open OMA.R_Erdos1052_erdos_1052_R5 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1.H2 := by
  intro n hn ha1
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr
      (by rw [Nat.factorization_def n Nat.prime_two]; omega), hn0⟩
  have hrat_full : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := fun p hp => by
      have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      push_cast; field_simp [hp0]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib,
      show (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * n by
        exact_mod_cast prod_eq_two_mul hn,
      show (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n by
        exact_mod_cast Nat.prod_factorization_pow_eq_self hn0]
    field_simp [Nat.cast_ne_zero.mpr hn0]
  have hrat : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem] at hrat_full
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.cast_ofNat] using hrat_full
  refine ⟨hrat, ?_⟩
  have h1 : ∀ s : Finset ℕ, 1 + ∑ p ∈ s, ((p : ℚ) ^ n.factorization p)⁻¹ ≤
      ∏ p ∈ s, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have : (0 : ℚ) ≤ ((a : ℚ) ^ n.factorization a)⁻¹ := by positivity
      have : (0 : ℚ) ≤ ∑ p ∈ s, ((p : ℚ) ^ n.factorization p)⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
  have h2pos : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hsum : (0 : ℚ) ≤ ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have := h1 (n.primeFactors.erase 2)
  nlinarith
