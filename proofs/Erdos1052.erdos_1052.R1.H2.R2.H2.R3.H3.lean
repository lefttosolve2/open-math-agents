import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn hmod h5n hrat
  refine ⟨OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn, ?_⟩
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have h2pow : ((2 : ℚ) ^ 2) ≤ (2 : ℚ) ^ padicValNat 2 n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha2
  have h2inv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ ((2 : ℚ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 2) h2pow
  have h5e : 1 ≤ n.factorization 5 :=
    (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd hn.2.ne' h5n
  have h5pow : ((5 : ℚ) ^ 1) ≤ (5 : ℚ) ^ n.factorization 5 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) h5e
  have h5inv : ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ ((5 : ℚ) ^ 1)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℚ) < (5 : ℚ) ^ 1) h5pow
  have hA : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 := by norm_num at h2inv; linarith
  have hB : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 6 / 5 := by norm_num at h5inv; linarith
  have hA0 : (0 : ℚ) ≤ 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hB0 : (0 : ℚ) ≤ 1 + ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
  have hAB : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ 3 / 2 := by nlinarith
  have hR0 : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith
