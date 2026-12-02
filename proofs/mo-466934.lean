import OMAStatements.S_mo_466934

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  have hr : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (Real.cos r * Real.cos s) ^ 2 + (Real.cos r * Real.sin s) ^ 2 + Real.sin r ^ 2
        = Real.cos r ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) + Real.sin r ^ 2 := by ring
      _ = Real.sin r ^ 2 + Real.cos r ^ 2 := by rw [hs]; ring
      _ = 1 := hr
  · calc (-Real.cos r * Real.sin s) ^ 2 + (Real.cos r * Real.cos s) ^ 2
        = Real.cos r ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) := by ring
      _ = Real.cos r ^ 2 := by rw [hs]; ring
  · calc (-Real.sin r * Real.cos s) ^ 2 + (-Real.sin r * Real.sin s) ^ 2 + Real.cos r ^ 2
        = Real.sin r ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) + Real.cos r ^ 2 := by ring
      _ = Real.sin r ^ 2 + Real.cos r ^ 2 := by rw [hs]; ring
      _ = 1 := hr
  · ring
  · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos r).mul_const (Real.sin s)
  · exact Real.hasDerivAt_sin r
