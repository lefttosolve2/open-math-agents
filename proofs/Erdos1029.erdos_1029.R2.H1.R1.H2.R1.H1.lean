import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1

/-! The exponential series bounds a binomial coefficient, and summation gives the weight bound. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1.H1 := by
  classical
  constructor
  · intro M k hk
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hterm := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
    rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by simp [← Real.exp_nat_mul]] at hterm
    apply (Nat.choose_le_pow_div k M).trans
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
    calc
      (M : ℝ) ^ k / k.factorial * (k : ℝ) ^ k =
          ((k : ℝ) ^ k / k.factorial) * (M : ℝ) ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hterm (by positivity)
  · intro M k T g w p B _ hpos hS hB
    apply (Finset.sum_le_sum hS).trans
    simpa [Finset.card_powersetCard, mul_assoc] using
      (mul_le_mul_of_nonneg_right hB hpos.le)
