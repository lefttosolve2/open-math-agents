import OMAStatements.S_arxiv_2609_10178

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc hc1 hR_meas hR_bd hRu hRv f hf_meas hf_int hf2_int hf_mean
  let K : X → X → ℝ := fun u v => R u v - c
  have hK_nonneg : ∀ u v, 0 ≤ K u v := fun u v => sub_nonneg.mpr (hR_bd u v).1
  have hK_le : ∀ u v, K u v ≤ B - c := fun u v => sub_le_sub_right (hR_bd u v).2 c
  have hK_meas : Measurable (Function.uncurry K) := hR_meas.sub measurable_const
  have hK_int_v : ∀ u, Integrable (fun v => K u v) μ := fun u =>
    (integrable_const (B - c)).mono' (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hK_nonneg u v)]
        exact hK_le u v)
  have hK_int_u : ∀ v, Integrable (fun u => K u v) μ := fun v =>
    (integrable_const (B - c)).mono' (hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hK_nonneg u v)]
        exact hK_le u v)
  have hKu : ∀ u, (∫ v, K u v ∂μ) = 1 - c := fun u => by
    have h1 : (∫ v, K u v ∂μ) = (∫ v, R u v ∂μ) - ∫ _v : X, c ∂μ :=
      integral_sub ((hK_int_v u).add (integrable_const c) |>.congr (Filter.Eventually.of_forall fun v => by simp [K]))
        (integrable_const c)
    rw [h1, hRu u, integral_const]
    simp [Measure.real]
  have hKv : ∀ v, (∫ u, K u v ∂μ) = 1 - c := fun v => by
    have h1 : (∫ u, K u v ∂μ) = (∫ u, R u v ∂μ) - ∫ _u : X, c ∂μ :=
      integral_sub ((hK_int_u v).add (integrable_const c) |>.congr (Filter.Eventually.of_forall fun u => by simp [K]))
        (integrable_const c)
    rw [h1, hRv v, integral_const]
    simp [Measure.real]
  have hKf_int : ∀ u, Integrable (fun v => K u v * f v) μ := fun u =>
    (hf_int.norm.const_mul (B - c)).mono'
      ((hK_meas.comp (measurable_const.prodMk measurable_id)).mul hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [norm_mul, Real.norm_of_nonneg (hK_nonneg u v)]
        exact mul_le_mul_of_nonneg_right (hK_le u v) (norm_nonneg _))
  have hKf2_int : ∀ u, Integrable (fun v => K u v * f v ^ 2) μ := fun u =>
    (hf2_int.const_mul (B - c)).mono'
      ((hK_meas.comp (measurable_const.prodMk measurable_id)).mul (hf_meas.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [norm_mul, Real.norm_of_nonneg (hK_nonneg u v), Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hK_le u v) (sq_nonneg _))
  have h_eq : ∀ u, (∫ v, R u v * f v ∂μ) = ∫ v, K u v * f v ∂μ := fun u => by
    have h1 : (fun v => R u v * f v) = fun v => K u v * f v + c * f v := by
      ext v; simp [K]; ring
    rw [h1, integral_add (hKf_int u) (hf_int.const_mul c), integral_const_mul, hf_mean, mul_zero,
      add_zero]
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h_pw : ∀ u, (∫ v, K u v * f v ∂μ) ^ 2 ≤ (1 - c) * ∫ v, K u v * f v ^ 2 ∂μ := by
    intro u
    let I := ∫ v, K u v * f v ∂μ
    let t := I / (1 - c)
    have h_nonneg : 0 ≤ ∫ v, K u v * (f v - t) ^ 2 ∂μ :=
      integral_nonneg fun v => mul_nonneg (hK_nonneg u v) (sq_nonneg _)
    have h_expand : (fun v => K u v * (f v - t) ^ 2) =
        fun v => (K u v * f v ^ 2 - (2 * t) * (K u v * f v)) + t ^ 2 * K u v := by
      ext v; ring
    have h_int12 : Integrable (fun v => K u v * f v ^ 2 - (2 * t) * (K u v * f v)) μ :=
      (hKf2_int u).sub ((hKf_int u).const_mul (2 * t))
    rw [h_expand, integral_add h_int12 ((hK_int_v u).const_mul (t ^ 2)),
      integral_sub (hKf2_int u) ((hKf_int u).const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hKu u] at h_nonneg
    have h_simp : (∫ v, K u v * f v ^ 2 ∂μ) - 2 * t * I + t ^ 2 * (1 - c) =
        (∫ v, K u v * f v ^ 2 ∂μ) - I ^ 2 / (1 - c) := by
      dsimp [t]
      field_simp [h1c_pos.ne']
      ring
    rw [h_simp] at h_nonneg
    have h_div : I ^ 2 / (1 - c) ≤ ∫ v, K u v * f v ^ 2 ∂μ := sub_nonneg.mp h_nonneg
    exact (div_le_iff₀' h1c_pos).mp h_div
  have h_prod_int : Integrable (fun p : X × X => K p.1 p.2 * f p.2 ^ 2) (μ.prod μ) := by
    have hf2_prod : Integrable (fun p : X × X => f p.2 ^ 2) (μ.prod μ) :=
      hf2_int.comp_snd μ
    exact (hf2_prod.const_mul (B - c)).mono'
      (hK_meas.mul (hf_meas.comp measurable_snd |>.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_of_nonneg (hK_nonneg p.1 p.2), Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hK_le p.1 p.2) (sq_nonneg _))
  have h_lhs_int : Integrable (fun u => (∫ v, K u v * f v ∂μ) ^ 2) μ := by
    let M : ℝ := (B - c) * ∫ v, ‖f v‖ ∂μ
    have h_sm : StronglyMeasurable (fun u => (∫ v, K u v * f v ∂μ) ^ 2) :=
      ((hK_meas.mul (hf_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right).pow 2
    refine (integrable_const (M ^ 2)).mono' h_sm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h_abs : |∫ v, K u v * f v ∂μ| ≤ M := by
      calc |∫ v, K u v * f v ∂μ|
          ≤ ∫ v, ‖K u v * f v‖ ∂μ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun v => K u v * f v)
        _ ≤ ∫ v, (B - c) * ‖f v‖ ∂μ := by
            refine integral_mono (hKf_int u).norm (hf_int.norm.const_mul (B - c)) fun v => ?_
            rw [norm_mul, Real.norm_of_nonneg (hK_nonneg u v)]
            exact mul_le_mul_of_nonneg_right (hK_le u v) (norm_nonneg _)
        _ = M := integral_const_mul _ _
    have hM_nonneg : 0 ≤ M := mul_nonneg (sub_nonneg.mpr (le_trans (hR_bd u u).1 (hR_bd u u).2))
      (integral_nonneg fun v => norm_nonneg _)
    calc (∫ v, K u v * f v ∂μ) ^ 2
        = |∫ v, K u v * f v ∂μ| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := by nlinarith [abs_nonneg (∫ v, K u v * f v ∂μ)]
  have h_rhs_int : Integrable (fun u => (1 - c) * ∫ v, K u v * f v ^ 2 ∂μ) μ :=
    h_prod_int.integral_prod_left.const_mul (1 - c)
  calc (∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ)
      = ∫ u, (∫ v, K u v * f v ∂μ) ^ 2 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [h_eq u]
    _ ≤ ∫ u, (1 - c) * ∫ v, K u v * f v ^ 2 ∂μ ∂μ :=
        integral_mono h_lhs_int h_rhs_int h_pw
    _ = (1 - c) * ∫ u, ∫ v, K u v * f v ^ 2 ∂μ ∂μ := integral_const_mul _ _
    _ = (1 - c) * ∫ v, ∫ u, K u v * f v ^ 2 ∂μ ∂μ := by
        rw [integral_integral_swap h_prod_int]
    _ = (1 - c) * ∫ v, (1 - c) * f v ^ 2 ∂μ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [integral_mul_const, hKv v]
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by
        rw [integral_const_mul]
        ring
