import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn hmod h5 hrat
  have hpos : 0 < n := hn.2
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have h2dvd : 2 ∣ n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr (show 1 ≤ padicValNat 2 n by omega)
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hcard : n.primeFactors.card ≤ padicValNat 2 n + 2 := by
    have hfilt : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    have h1 := card_odd_primeFactors_le hn
    rw [← hfilt] at h1
    have h2 := Finset.card_erase_add_one h2mem
    omega
  refine ⟨hcard, ?_⟩
  have h5p : Nat.Prime 5 := by decide
  have he5 : 1 ≤ n.factorization 5 :=
    (h5p.pow_dvd_iff_le_factorization hpos.ne').mp (by simpa using h5)
  have h2pow : (4 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
    have hnat : 2 ^ 2 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by omega) ha2
    have hq : ((2 ^ 2 : ℕ) : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by exact_mod_cast hnat
    simpa using hq
  have h5pow : (5 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
    have hnat : 5 ^ 1 ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by omega) he5
    have hq : ((5 ^ 1 : ℕ) : ℚ) ≤ ((5 ^ n.factorization 5 : ℕ) : ℚ) := by exact_mod_cast hnat
    simpa using hq
  have hinv2 : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 4 := by
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ padicValNat 2 n := by positivity
    have hmul : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ * (2 : ℚ) ^ padicValNat 2 n = 1 :=
      inv_mul_cancel₀ hpos2.ne'
    have hnonneg : (0 : ℚ) ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    nlinarith
  have hinv5 : ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 1 / 5 := by
    have hpos5 : (0 : ℚ) < (5 : ℚ) ^ n.factorization 5 := by positivity
    have hmul : ((5 : ℚ) ^ n.factorization 5)⁻¹ * (5 : ℚ) ^ n.factorization 5 = 1 :=
      inv_mul_cancel₀ hpos5.ne'
    have hnonneg : (0 : ℚ) ≤ ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
    nlinarith
  have hterm2 : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 := by linarith
  have hterm5 : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 6 / 5 := by linarith
  have hterm2_pos : (0 : ℚ) ≤ (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hterm5_pos : (0 : ℚ) ≤ (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
  have hmul_le : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ 3 / 2 := by
    have h := mul_le_mul hterm2 hterm5 hterm5_pos (by norm_num)
    linarith
  set P := ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hP_nonneg : (0 : ℚ) ≤ P := Finset.prod_nonneg fun p _ => by positivity
  have h2_le : (2 : ℚ) ≤ (3 / 2 : ℚ) * P := by
    have hstep := mul_le_mul_of_nonneg_right hmul_le hP_nonneg
    linarith
  linarith
