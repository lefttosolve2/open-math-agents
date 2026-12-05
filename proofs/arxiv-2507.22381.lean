import OMAStatements.S_arxiv_2507_22381

-- Problem: arxiv-2507.22381
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω a
  have ha : a = Real.sqrt (2 * (n:ℝ) / ω) := rfl
  have hn : (0:ℝ) ≤ 2 * (n:ℝ) / ω := by positivity
  have ha2 : a ^ 2 = 2 * (n:ℝ) / ω := by rw [ha]; exact Real.sq_sqrt hn
  have hw : ω ^ 2 * (2 * (n:ℝ) / ω) = 2 * n * ω := by
    have := hω.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  have key : ∀ x : ℝ, Real.sqrt (2 * (n:ℝ) * ω - ω ^ 2 * (a * x) ^ 2) = Real.sqrt (2 * (n:ℝ) * ω) * Real.sqrt (1 - x ^ 2) := by
    intro x
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_pow, ha2]
    linear_combination (-(x ^ 2)) * hw
  have h1 := intervalIntegral.mul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1) (f := fun z => Real.sqrt (2 * (n:ℝ) * ω - ω ^ 2 * z ^ 2)) (c := a)
  simp only [key] at h1
  have e : (∫ z in (-a)..a, Real.sqrt (2 * (n:ℝ) * ω - ω ^ 2 * z ^ 2)) = ∫ z in (a * -1)..(a * 1), Real.sqrt (2 * (n:ℝ) * ω - ω ^ 2 * z ^ 2) := by
    rw [mul_neg_one, mul_one]
  rw [e, ← h1, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  have hprod : a * Real.sqrt (2 * (n:ℝ) * ω) = 2 * n := by
    rw [ha, ← Real.sqrt_mul hn]
    have e2 : 2 * (n:ℝ) / ω * (2 * n * ω) = (2 * n) ^ 2 := by
      have := hω.ne'
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [e2, Real.sqrt_sq (by positivity)]
  linear_combination (Real.pi / 2) * hprod
