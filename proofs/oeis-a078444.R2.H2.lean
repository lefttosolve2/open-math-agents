import OMAReductions.R_oeis_a078444_R2

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab hgap
  have hgap_nonneg : 0 ≤ Real.sqrt b - Real.sqrt a :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  have hgap_sq : (Real.sqrt b - Real.sqrt a) ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hgap_nonneg zero_le_one).mpr hgap
  rw [Real.sqrt_mul ha.le b]
  nlinarith only [hgap_sq, Real.sq_sqrt ha.le, Real.sq_sqrt (ha.le.trans hab)]
