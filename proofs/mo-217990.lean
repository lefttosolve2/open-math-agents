import OMAStatements.S_mo_217990

open OMA.S_mo_217990 in
theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    rcases le_total 0 x with h | h
    · simp [flux3, fluxThreeHalves, abs_of_nonneg h, mul_nonneg h h, Real.sqrt_mul_self h]
    · by_cases hz : x = 0
      · simp [hz, flux3, fluxThreeHalves]
      have hn : x < 0 := lt_of_le_of_ne h hz
      have ht : ¬ 0 ≤ x * -x := not_le.mpr (mul_neg_of_neg_of_pos hn (neg_pos.mpr hn))
      simp only [flux3, fluxThreeHalves, abs_of_nonpos h, if_neg ht]
      rw [← neg_mul, Real.sqrt_mul_self (neg_nonneg.mpr h), neg_neg]
  · intro y
    by_cases h : 0 ≤ y
    · simp [flux3, fluxThreeHalves, h, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h]
    · have h' : 0 ≤ -y := by linarith
      simp [flux3, fluxThreeHalves, h, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h']
