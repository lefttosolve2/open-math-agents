import OMAStatements.S_arxiv_2507_22381

theorem OMA.X_arxiv_2507_22381.semi (a : ℝ) (ha : 0 < a) :
    (∫ z in (-a)..a, Real.sqrt (a ^ 2 - z ^ 2)) = a ^ 2 * Real.pi / 2 := by
  have h1 := intervalIntegral.integral_comp_mul_left (fun z => Real.sqrt (a ^ 2 - z ^ 2))
    (a := -1) (b := 1) ha.ne'
  simp only [mul_neg, mul_one] at h1
  have h2 : (∫ x in (-1 : ℝ)..1, Real.sqrt (a ^ 2 - (a * x) ^ 2)) =
      ∫ x in (-1 : ℝ)..1, a * Real.sqrt (1 - x ^ 2) := by
    congr 1; funext x
    rw [show a ^ 2 - (a * x) ^ 2 = a ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [h2, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul] at h1
  field_simp at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  simp only
  set a := Real.sqrt (2 * (n : ℝ) / ω) with ha_def
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := Real.sq_sqrt (by positivity)
  have key : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2) = ω * Real.sqrt (a ^ 2 - z ^ 2) := by
    intro z
    rw [show 2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2 = ω ^ 2 * (a ^ 2 - z ^ 2) by
      rw [ha2]; field_simp]
    rw [Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (2 * (n : ℝ) / ω)) with h0 | hpos
  · rw [← ha_def] at h0
    have : (n : ℝ) = 0 := by
      have : a ^ 2 = 0 := by rw [← h0]; ring
      rw [ha2] at this
      field_simp at this
      linarith
    rw [← h0, this]; simp
  · rw [← ha_def] at hpos
    rw [OMA.X_arxiv_2507_22381.semi a hpos, ha2]
    field_simp
