import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H1 := by
  intro n hn h5
  have hpos : 0 < n := hn.2
  have hv1 : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr hv1
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have h5p : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨h5p, h5, hpos.ne'⟩⟩
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hpos.ne'
  have hbalQ : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hbal
  have hselfQ : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
    exact_mod_cast hself
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hprod_rat : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hdiv : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) /
        (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = 2 := by
      rw [hbalQ, hselfQ]
      field_simp [hnQ]
    rw [← Finset.prod_div_distrib] at hdiv
    rw [← hdiv]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
      have hp_pos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact pow_ne_zero _ hp_pos
    field_simp [hp0]
    ring
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h5mem, hfac2] at hprod_rat
  simpa [mul_assoc] using hprod_rat
