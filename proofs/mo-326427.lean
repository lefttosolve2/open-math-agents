import OMAStatements.S_mo_326427

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  intro H hH
  constructor
  · intro u v hu hv hn
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hu' := abs_le.mp hu
    by_cases hv0 : v = 0
    · have hu0 : u ≠ 0 := by simpa [hv0] using hn
      simp only [hv0, zero_mul, add_zero]
      have habs : 0 ≤ |u| := abs_nonneg _
      have : |u| ≠ 0 := abs_ne_zero.mpr hu0
      omega
    · rcases lt_or_gt_of_ne hv0 with hneg | hpos
      · have hm : 0 ≤ (-v - 1) * (H + 1) := mul_nonneg (by omega) (by omega)
        have he : u + v * (H + 1) ≤ -1 := by nlinarith
        have := neg_le_abs (u + v * (H + 1))
        omega
      · have hm : 0 ≤ (v - 1) * (H + 1) := mul_nonneg (by omega) (by omega)
        have he : 1 ≤ u + v * (H + 1) := by nlinarith
        exact le_trans he (le_abs_self _)
  · simp