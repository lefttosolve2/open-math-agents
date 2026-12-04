import OMAStatements.S_arxiv_2203_10687

-- Problem: arxiv-2203.10687
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m hm r hr
  have hcos : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.cos (InnerProductGeometry.angle p.1 p.2)) (OMA.S_arxiv_2203_10687.angleDomain m r) := by
    have hN : ∀ x x' : EuclideanSpace ℝ (Fin m), r ≤ ‖x‖ → r ≤ ‖x'‖ →
        ‖(‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')‖ ≤ 2 / r * ‖x - x'‖ := by
      intro x x' hx hx'
      have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
      have hx'0 : 0 < ‖x'‖ := lt_of_lt_of_le hr hx'
      have hdecomp : (‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x') =
          ‖x‖⁻¹ • (x - x') + (‖x‖⁻¹ - ‖x'‖⁻¹) • x' := by
        rw [smul_sub, sub_smul]
        abel
      have h1 : ‖‖x‖⁻¹ • (x - x')‖ = ‖x‖⁻¹ * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
      have h2 : ‖(‖x‖⁻¹ - ‖x'‖⁻¹) • x'‖ ≤ ‖x‖⁻¹ * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h3 : ‖x‖⁻¹ - ‖x'‖⁻¹ = (‖x'‖ - ‖x‖) / (‖x‖ * ‖x'‖) := by
          field_simp
        rw [h3, abs_div, abs_of_pos (mul_pos hx0 hx'0)]
        have h4 : |‖x'‖ - ‖x‖| ≤ ‖x - x'‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le x x'
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx0 hx'0)]
        have h5 : ‖x‖⁻¹ * ‖x - x'‖ * (‖x‖ * ‖x'‖) = ‖x - x'‖ * ‖x'‖ := by
          field_simp
        rw [h5]
        exact mul_le_mul_of_nonneg_right h4 hx'0.le
      have h6 : ‖x‖⁻¹ ≤ 1 / r := by
        rw [one_div]
        exact inv_anti₀ hr hx
      have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (x - x'))
      have e : 2 / r * ‖x - x'‖ = 1 / r * ‖x - x'‖ + 1 / r * ‖x - x'‖ := by ring
      calc ‖(‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')‖
          = ‖‖x‖⁻¹ • (x - x') + (‖x‖⁻¹ - ‖x'‖⁻¹) • x'‖ := by rw [hdecomp]
        _ ≤ ‖‖x‖⁻¹ • (x - x')‖ + ‖(‖x‖⁻¹ - ‖x'‖⁻¹) • x'‖ := norm_add_le _ _
        _ ≤ 2 / r * ‖x - x'‖ := by
          rw [h1]
          linarith
    have hunit : ∀ x : EuclideanSpace ℝ (Fin m), r ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := by
      intro x hx
      have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
    have hcosv : ∀ x y : EuclideanSpace ℝ (Fin m),
        Real.cos (InnerProductGeometry.angle x y) = inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
      intro x y
      rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right,
        div_eq_mul_inv, mul_inv]
      ring
    refine LipschitzOnWith.uniformContinuousOn (K := Real.toNNReal (4 / r))
      (LipschitzOnWith.of_dist_le_mul ?_)
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    show |Real.cos (InnerProductGeometry.angle x y) -
      Real.cos (InnerProductGeometry.angle x' y')| ≤ 4 / r * dist (x, y) (x', y')
    rw [hcosv, hcosv]
    have hsplit : inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) - inner ℝ (‖x'‖⁻¹ • x') (‖y'‖⁻¹ • y') =
        inner ℝ ((‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')) (‖y‖⁻¹ • y) +
          inner ℝ (‖x'‖⁻¹ • x') ((‖y‖⁻¹ • y) - (‖y'‖⁻¹ • y')) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    have b1 := abs_real_inner_le_norm ((‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')) (‖y‖⁻¹ • y)
    have b2 := abs_real_inner_le_norm (‖x'‖⁻¹ • x') ((‖y‖⁻¹ • y) - (‖y'‖⁻¹ • y'))
    rw [hunit y hy, mul_one] at b1
    rw [hunit x' hx', one_mul] at b2
    have n1 := hN x x' hx hx'
    have n2 := hN y y' hy hy'
    have d1 : ‖x - x'‖ ≤ dist (x, y) (x', y') := by
      rw [← dist_eq_norm]
      exact le_max_left _ _
    have d2 : ‖y - y'‖ ≤ dist (x, y) (x', y') := by
      rw [← dist_eq_norm]
      exact le_max_right _ _
    have hr2 : 0 ≤ 2 / r := by positivity
    have m1 := mul_le_mul_of_nonneg_left d1 hr2
    have m2 := mul_le_mul_of_nonneg_left d2 hr2
    have e4 : 4 / r * dist (x, y) (x', y') =
        2 / r * dist (x, y) (x', y') + 2 / r * dist (x, y) (x', y') := by ring
    have hab := abs_add_le (inner ℝ ((‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')) (‖y‖⁻¹ • y))
      (inner ℝ (‖x'‖⁻¹ • x') ((‖y‖⁻¹ • y) - (‖y'‖⁻¹ • y')))
    linarith
  refine ⟨hcos, ?_⟩
  have hg : UniformContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hmaps : Set.MapsTo
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.cos (InnerProductGeometry.angle p.1 p.2)) (OMA.S_arxiv_2203_10687.angleDomain m r) (Set.Icc (-1) 1) :=
    fun p _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcomp := hg.comp hcos hmaps
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Real.sin (InnerProductGeometry.angle p.1 p.2)) =
      (fun t : ℝ => Real.sqrt (1 - t ^ 2)) ∘
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          Real.cos (InnerProductGeometry.angle p.1 p.2)) := by
    funext p
    exact Real.sin_eq_sqrt_one_sub_cos_sq (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  rw [heq]
  exact hcomp
