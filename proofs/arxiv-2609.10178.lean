import OMAStatements.S_arxiv_2609_10178

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc0 hc1 hR_meas hR_bound hR_row hR_col f hf_meas hf_int hf2_int hf_zero
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
  let Q : X → X → ℝ := fun u v => (R u v - c) / (1 - c)
  let M : ℝ := (B - c) / (1 - c)
  have hQ_nonneg : ∀ u v, 0 ≤ Q u v := fun u v =>
    div_nonneg (sub_nonneg.mpr (hR_bound u v).1) h1c_pos.le
  have hQ_le : ∀ u v, Q u v ≤ M := fun u v =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hR_bound u v).2 c) h1c_pos.le
  have hQ_meas : Measurable (Function.uncurry Q) :=
    ((hR_meas.sub measurable_const).div_const (1 - c))
  have hQ_meas_right : ∀ u, Measurable (Q u) := fun u =>
    hQ_meas.comp (measurable_const.prodMk measurable_id)
  have hQ_meas_left : ∀ v, Measurable (fun u => Q u v) := fun v =>
    hQ_meas.comp (measurable_id.prodMk measurable_const)
  have hQ_int_right : ∀ u, Integrable (Q u) μ := fun u =>
    Integrable.of_bound (hQ_meas_right u).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hQ_nonneg u v)]
        exact hQ_le u v)
  have hQ_int_left : ∀ v, Integrable (fun u => Q u v) μ := fun v =>
    Integrable.of_bound (hQ_meas_left v).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hQ_nonneg u v)]
        exact hQ_le u v)
  have hQ_row : ∀ u, (∫ v, Q u v ∂μ) = 1 := by
    intro u
    have h1 : (∫ v, (R u v - c) / (1 - c) ∂μ) = (∫ v, R u v - c ∂μ) / (1 - c) :=
      integral_div (1 - c) (fun v => R u v - c)
    have hR_int : Integrable (R u) μ :=
      Integrable.of_bound (hR_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (max |c| |B|) (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · linarith [(hR_bound u v).1, neg_abs_le c, le_max_left |c| |B|]
          · linarith [(hR_bound u v).2, le_abs_self B, le_max_right |c| |B|])
    have h_const : (∫ _ : X, c ∂μ) = c := by simp
    rw [h1, integral_sub hR_int (integrable_const c), hR_row u, h_const, div_self h1c_ne]
  have hQ_col : ∀ v, (∫ u, Q u v ∂μ) = 1 := by
    intro v
    have h1 : (∫ u, (R u v - c) / (1 - c) ∂μ) = (∫ u, R u v - c ∂μ) / (1 - c) :=
      integral_div (1 - c) (fun u => R u v - c)
    have hR_int : Integrable (fun u => R u v) μ :=
      Integrable.of_bound (hR_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (max |c| |B|) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · linarith [(hR_bound u v).1, neg_abs_le c, le_max_left |c| |B|]
          · linarith [(hR_bound u v).2, le_abs_self B, le_max_right |c| |B|])
    have h_const : (∫ _ : X, c ∂μ) = c := by simp
    rw [h1, integral_sub hR_int (integrable_const c), hR_col v, h_const, div_self h1c_ne]
  have hQf_int : ∀ u, Integrable (fun v => Q u v * f v) μ := fun u =>
    hf_int.bdd_mul (hQ_meas_right u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hQ_nonneg u v)]
        exact hQ_le u v)
  have hQf2_int : ∀ u, Integrable (fun v => Q u v * f v ^ 2) μ := fun u =>
    hf2_int.bdd_mul (hQ_meas_right u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hQ_nonneg u v)]
        exact hQ_le u v)
  have hRf_eq : ∀ u, (∫ v, R u v * f v ∂μ) = (1 - c) * ∫ v, Q u v * f v ∂μ := by
    intro u
    have h_eq : (fun v => R u v * f v) = (fun v => (1 - c) * (Q u v * f v) + c * f v) := by
      ext v
      dsimp [Q]
      field_simp [h1c_ne]
      ring
    rw [h_eq, integral_add ((hQf_int u).const_mul (1 - c)) (hf_int.const_mul c),
      integral_const_mul, integral_const_mul, hf_zero, mul_zero, add_zero]
  have hjensen : ∀ u, (∫ v, Q u v * f v ∂μ) ^ 2 ≤ ∫ v, Q u v * f v ^ 2 ∂μ := by
    intro u
    set t := ∫ v, Q u v * f v ∂μ
    have h_nonneg : 0 ≤ ∫ v, Q u v * (f v - t) ^ 2 ∂μ :=
      integral_nonneg fun v => mul_nonneg (hQ_nonneg u v) (sq_nonneg _)
    have h_expand : (fun v => Q u v * (f v - t) ^ 2) =
        (fun v => Q u v * f v ^ 2 - 2 * t * (Q u v * f v) + t ^ 2 * Q u v) := by
      ext v
      ring
    have h_int_sub : Integrable (fun v => Q u v * f v ^ 2 - 2 * t * (Q u v * f v)) μ :=
      (hQf2_int u).sub ((hQf_int u).const_mul (2 * t))
    have h_int_add : (∫ v, Q u v * f v ^ 2 - 2 * t * (Q u v * f v) + t ^ 2 * Q u v ∂μ) =
        (∫ v, Q u v * f v ^ 2 ∂μ) - 2 * t * t + t ^ 2 * 1 := by
      rw [integral_add h_int_sub ((hQ_int_right u).const_mul (t ^ 2)),
        integral_sub (hQf2_int u) ((hQf_int u).const_mul (2 * t)),
        integral_const_mul, integral_const_mul, hQ_row u]
    rw [h_expand, h_int_add] at h_nonneg
    linarith
  have hLHS_int : Integrable (fun u => (∫ v, R u v * f v ∂μ) ^ 2) μ := by
    have hR_prod_meas : StronglyMeasurable (Function.uncurry fun u v => R u v * f v) :=
      (hR_meas.mul (hf_meas.comp measurable_snd)).stronglyMeasurable
    have h_sm : StronglyMeasurable (fun u => (∫ v, R u v * f v ∂μ) ^ 2) :=
      hR_prod_meas.integral_prod_right.pow 2
    refine Integrable.of_bound h_sm.aestronglyMeasurable
      ((1 - c) ^ 2 * (M * ∫ v, f v ^ 2 ∂μ)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hRf_eq u, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (hjensen u).trans ?_
    calc (∫ v, Q u v * f v ^ 2 ∂μ)
        ≤ ∫ v, M * f v ^ 2 ∂μ :=
          integral_mono (hQf2_int u) (hf2_int.const_mul M) fun v =>
            mul_le_mul_of_nonneg_right (hQ_le u v) (sq_nonneg _)
      _ = M * ∫ v, f v ^ 2 ∂μ := integral_const_mul M (fun v => f v ^ 2)
  have hRHS_prod_int : Integrable (Function.uncurry fun u v => Q u v * f v ^ 2) (μ.prod μ) := by
    have hf2_prod : Integrable (fun p : X × X => f p.2 ^ 2) (μ.prod μ) := by
      simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) μ).mul_prod hf2_int
    exact hf2_prod.bdd_mul (c := M) hQ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hQ_nonneg p.1 p.2)]
        exact hQ_le p.1 p.2)
  have hRHS_int : Integrable (fun u => ∫ v, Q u v * f v ^ 2 ∂μ) μ :=
    hRHS_prod_int.integral_prod_left
  calc (∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ)
      = ∫ u, (1 - c) ^ 2 * (∫ v, Q u v * f v ∂μ) ^ 2 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [hRf_eq u, mul_pow]
    _ = (1 - c) ^ 2 * ∫ u, (∫ v, Q u v * f v ∂μ) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ (1 - c) ^ 2 * ∫ u, (∫ v, Q u v * f v ^ 2 ∂μ) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine integral_mono ?_ hRHS_int hjensen
        have h_eq : (fun u => (∫ v, Q u v * f v ∂μ) ^ 2) =
            fun u => ((1 - c) ^ 2)⁻¹ * (∫ v, R u v * f v ∂μ) ^ 2 := by
          ext u
          rw [hRf_eq u, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 h1c_ne)]
        rw [h_eq]
        exact hLHS_int.const_mul _
    _ = (1 - c) ^ 2 * ∫ v, (∫ u, Q u v * f v ^ 2 ∂μ) ∂μ := by
        rw [integral_integral_swap hRHS_prod_int]
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [integral_mul_const, hQ_col v, one_mul]
