import OMAStatements.S_mo_217990

open OMA.S_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    by_cases hx : 0 ≤ x
    · have h : x * |x| = x ^ 2 := by rw [abs_of_nonneg hx]; ring
      rw [fluxThreeHalves, flux3, h, if_pos (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
    · have hneg : x < 0 := lt_of_not_ge hx
      have hm : x * |x| < 0 := mul_neg_of_neg_of_pos hneg (abs_pos.mpr hneg.ne)
      have h : -(x * |x|) = x ^ 2 := by rw [abs_of_neg hneg]; ring
      rw [fluxThreeHalves, flux3, if_neg (not_le.mpr hm), h, Real.sqrt_sq_eq_abs, abs_of_neg hneg, neg_neg]
  · intro y
    by_cases hy : 0 ≤ y
    · rw [fluxThreeHalves, if_pos hy, flux3, abs_of_nonneg (Real.sqrt_nonneg y), ← sq, Real.sq_sqrt hy]
    · have hn : 0 < -y := neg_pos.mpr (lt_of_not_ge hy)
      rw [fluxThreeHalves, if_neg hy, flux3, abs_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.2 hn)), neg_neg,
        neg_mul, ← sq, Real.sq_sqrt hn.le, neg_neg]
