import OMAStatements.S_mo_203822

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ _ _
  simp only [Nat.sub_self, pow_zero, one_mul, integral_id]
  have integralValue : ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = 1 / 2 := by
    norm_num
  have rootSquared : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [integralValue, ← rootSquared, neg_div]
  exact (Commute.all σ (Real.sqrt 2 / 2)).sq_eq_sq_iff_eq_or_eq_neg
