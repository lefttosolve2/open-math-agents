import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H1
-- Credit: @trnorga

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
lemma OMA.abund {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hpos.ne']; exact (sum_udiv_of_isUnitaryPerfect hn).2
  rw [Finset.prod_congr rfl (fun (p : ℕ) hp => show 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) by
      have : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero)
      push_cast; field_simp; ring), Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hbal,
    prod_primeFactors_pow_self hpos.ne']
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast; field_simp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n hn ha h3
  have hpos : 0 < n := hn.2
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h3m : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.2 ⟨by norm_num, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hA := OMA.abund hn
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h3m, h3, hv] at hA
  set R := ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hE : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) * R = 2 := by
    push_cast at hA; linear_combination hA
  refine ⟨hE, ?_⟩
  have h16 : (16 : ℚ) ≤ 2 ^ padicValNat 2 n := by
    calc (16 : ℚ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have hi : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h16
  have hi0 : 0 ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  nlinarith
