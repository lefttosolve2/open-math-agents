import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H3 := by
  intro n hn h3n hrat
  refine ⟨OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn, fun ha3 => ?_⟩
  have h2pow : ((2 : ℚ) ^ 3) ≤ (2 : ℚ) ^ padicValNat 2 n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3
  have h2inv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 3) h2pow
  have h3e : 1 ≤ n.factorization 3 :=
    (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hn.2.ne' h3n
  have h3pow : ((3 : ℚ) ^ 1) ≤ (3 : ℚ) ^ n.factorization 3 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) h3e
  have h3inv : ((3 : ℚ) ^ n.factorization 3)⁻¹ ≤ ((3 : ℚ) ^ 1)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℚ) < (3 : ℚ) ^ 1) h3pow
  have hA : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 9 / 8 := by norm_num at h2inv; linarith
  have hB : (1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹ ≤ 4 / 3 := by norm_num at h3inv; linarith
  have hA0 : (0 : ℚ) ≤ 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hB0 : (0 : ℚ) ≤ 1 + ((3 : ℚ) ^ n.factorization 3)⁻¹ := by positivity
  have hAB : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) ≤ 3 / 2 := by nlinarith
  have hR0 : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith
