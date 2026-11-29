import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H2 := by
  intro n ha he h
  have h2 : (4:ℚ) ≤ (2:ℚ) ^ padicValNat 2 n :=
    calc (4:ℚ) = (2:ℚ) ^ 2 := by norm_num
      _ ≤ (2:ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : (25:ℚ) ≤ (5:ℚ) ^ n.factorization 5 :=
    calc (25:ℚ) = (5:ℚ) ^ 2 := by norm_num
      _ ≤ (5:ℚ) ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) he
  have hx : ((2:ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  have hy : ((5:ℚ) ^ n.factorization 5)⁻¹ ≤ 1 / 25 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h5
  have hx0 : (0:ℚ) ≤ ((2:ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hy0 : (0:ℚ) ≤ ((5:ℚ) ^ n.factorization 5)⁻¹ := by positivity
  have hP0 : (0:ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have h1 := mul_le_mul (show (1:ℚ) + ((2:ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 by linarith)
    (show (1:ℚ) + ((5:ℚ) ^ n.factorization 5)⁻¹ ≤ 26 / 25 by linarith) (by linarith)
    (by norm_num : (0:ℚ) ≤ 5 / 4)
  have h3 := mul_le_mul_of_nonneg_right h1 hP0
  rw [h] at h3
  linarith

