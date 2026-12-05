import OMAStatements.S_arxiv_2203_10687

open InnerProductGeometry Metric

lemma OMA.normLip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (x y : E) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 / r * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0]
  have h1 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
    rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_mul, abs_of_pos hx0, abs_of_pos hy0]
    field_simp
  rw [h1]
  have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have h3 : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx
  have h4 : 0 ≤ ‖x - y‖ := norm_nonneg _
  calc ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by
        rw [div_eq_inv_mul]; gcongr
    _ ≤ r⁻¹ * ‖x - y‖ + r⁻¹ * ‖x - y‖ := by gcongr
    _ = 2 / r * ‖x - y‖ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  set D := OMA.S_arxiv_2203_10687.angleDomain m r
  let Φ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun p => (‖p.1‖⁻¹ • p.1, ‖p.2‖⁻¹ • p.2)
  have hΦ : UniformContinuousOn Φ D := by
    refine (LipschitzOnWith.of_dist_le' (K := 2 / r) ?_).uniformContinuousOn
    intro p hp q hq
    simp only [Φ]; rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hK : 0 ≤ 2 / r := by positivity
    rw [mul_max_of_nonneg _ _ hK]
    exact max_le_max (OMA.normLip hr _ _ hp.1 hq.1) (OMA.normLip hr _ _ hp.2 hq.2)
  set K := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hmaps : Set.MapsTo Φ D K := by
    intro p hp
    have h1 : p.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hp.1)
    have h2 : p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hp.2)
    simp only [K, Set.mem_prod, mem_sphere_zero_iff_norm, Φ]
    exact ⟨norm_smul_inv_norm h1, norm_smul_inv_norm h2⟩
  have hang : ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      angle p.1 p.2) K := by
    intro p hp
    simp only [K, Set.mem_prod, mem_sphere_zero_iff_norm] at hp
    have h1 : p.1 ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp.1
    have h2 : p.2 ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp.2
    exact (continuousAt_angle h1 h2).continuousWithinAt
  have heq : ∀ p ∈ D, angle (Φ p).1 (Φ p).2 = angle p.1 p.2 := by
    intro p hp
    have h1 : 0 < ‖p.1‖ := lt_of_lt_of_le hr hp.1
    have h2 : 0 < ‖p.2‖ := lt_of_lt_of_le hr hp.2
    simp only [Φ]
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr h1), angle_smul_right_of_pos _ _ (inv_pos.mpr h2)]
  constructor
  · have := (hK.uniformContinuousOn_of_continuous
      (Real.continuous_cos.comp_continuousOn hang)).comp hΦ hmaps
    refine this.congr ?_
    intro p hp
    simp only [Function.comp, heq p hp]
  · have := (hK.uniformContinuousOn_of_continuous
      (Real.continuous_sin.comp_continuousOn hang)).comp hΦ hmaps
    refine this.congr ?_
    intro p hp
    simp only [Function.comp, heq p hp]
