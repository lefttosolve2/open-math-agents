import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H1 := by
  intro n hn h5n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hn0).mpr hv
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have h5mem : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩⟩
  have hbal : ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have htot : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
          ((1 : ℚ) + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
      intro p hp
      have hp0 : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hbal, hself]
    have hn0q : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors _ h2mem] at htot
  rw [← Finset.mul_prod_erase (n.primeFactors.erase 2) _ h5mem] at htot
  rw [Nat.factorization_def n Nat.prime_two, ← mul_assoc] at htot
  simpa only [Nat.cast_ofNat] using htot
