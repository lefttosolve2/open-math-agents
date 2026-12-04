import OMAStatements.S_arxiv_2003_01415

open MeasureTheory Set OMA.S_arxiv_2003_01415

private lemma softTransform_bounds
    {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (c : C(X × X, ℝ)) (hc : ∀ p, 0 ≤ c p) (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : Continuous g) {A B : ℝ} (hA : ∀ y, A ≤ g y) (hB : ∀ y, g y ≤ B)
    (x : X) :
    -B ≤ softTransform c μ g x ∧ softTransform c μ g x ≤ -A + sSup (range c) := by
  have hne_c : (range c).Nonempty := ⟨c (x, x), ⟨(x, x), rfl⟩⟩
  have hbdd_c : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
  have hc_le : ∀ y, c (x, y) ≤ sSup (range c) := fun y => le_csSup hbdd_c ⟨(x, y), rfl⟩
  have hcont_exp : Continuous (fun y : X => Real.exp (g y - c (x, y))) :=
    Real.continuous_exp.comp (hg.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))
  have hint : Integrable (fun y : X => Real.exp (g y - c (x, y))) μ :=
    hcont_exp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlo : Real.exp (A - sSup (range c)) ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ := by
    calc Real.exp (A - sSup (range c))
        = ∫ _ : X, Real.exp (A - sSup (range c)) ∂μ := by simp [measure_univ]
      _ ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ := by
          refine integral_mono (integrable_const _) hint fun y => ?_
          exact Real.exp_le_exp.mpr (by linarith [hA y, hc_le y])
  have hhi : ∫ y, Real.exp (g y - c (x, y)) ∂μ ≤ Real.exp B := by
    calc ∫ y, Real.exp (g y - c (x, y)) ∂μ
        ≤ ∫ _ : X, Real.exp B ∂μ := by
          refine integral_mono hint (integrable_const _) fun y => ?_
          exact Real.exp_le_exp.mpr (by linarith [hB y, hc (x, y)])
      _ = Real.exp B := by simp [measure_univ]
  have hint_pos : 0 < ∫ y, Real.exp (g y - c (x, y)) ∂μ :=
    lt_of_lt_of_le (Real.exp_pos _) hlo
  unfold softTransform
  have hlog_lo : A - sSup (range c) ≤ Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) := by
    rw [← Real.log_exp (A - sSup (range c))]
    exact Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) ≤ B := by
    rw [← Real.log_exp B]
    exact Real.log_le_log hint_pos hhi
  exact ⟨by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have hf_bound : ∀ y, -‖f‖ ≤ f y ∧ f y ≤ ‖f‖ := fun y => by
    have h := ContinuousMap.norm_coe_le_norm f y
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h
  have hM_nn : 0 ≤ sSup (range c) := by
    have hbdd_c : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
    exact (hc (x, x)).trans (le_csSup hbdd_c ⟨(x, x), rfl⟩)
  have h1 : ∀ y, -‖f‖ ≤ softTransform c μ f y ∧
      softTransform c μ f y ≤ ‖f‖ + sSup (range c) := fun y => by
    have hb := softTransform_bounds c hc μ f.continuous
      (fun z => (hf_bound z).1) (fun z => (hf_bound z).2) y
    exact ⟨hb.1, by linarith [hb.2]⟩
  have hcont1 : Continuous (softTransform c μ f) := by
    unfold softTransform
    have hcont_int : Continuous (fun z : X => ∫ y, Real.exp (f y - c (z, y)) ∂μ) := by
      refine continuous_of_dominated
        (bound := fun _ : X => Real.exp ‖f‖) ?_ ?_ (integrable_const _) ?_
      · intro z
        exact (Real.continuous_exp.comp
          (f.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
      · intro z
        refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [(hf_bound y).2, hc (z, y)])
      · refine Filter.Eventually.of_forall fun y => ?_
        exact Real.continuous_exp.comp
          (continuous_const.sub (c.continuous.comp (continuous_id.prodMk continuous_const)))
    have hpos : ∀ z : X, ∫ y, Real.exp (f y - c (z, y)) ∂μ ≠ 0 := by
      intro z
      have hbdd_c : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
      have hlo : Real.exp (-‖f‖ - sSup (range c)) ≤ ∫ y, Real.exp (f y - c (z, y)) ∂μ := by
        calc Real.exp (-‖f‖ - sSup (range c))
            = ∫ _ : X, Real.exp (-‖f‖ - sSup (range c)) ∂μ := by simp [measure_univ]
          _ ≤ ∫ y, Real.exp (f y - c (z, y)) ∂μ := by
              refine integral_mono (integrable_const _)
                ((Real.continuous_exp.comp (f.continuous.sub
                  (c.continuous.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) fun y => ?_
              exact Real.exp_le_exp.mpr (by linarith [(hf_bound y).1, le_csSup hbdd_c ⟨(z, y), rfl⟩])
      exact (lt_of_lt_of_le (Real.exp_pos _) hlo).ne'
    exact (hcont_int.log hpos).neg
  have h2 := softTransform_bounds c hc ν hcont1
    (fun y => (h1 y).1) (fun y => (h1 y).2) x
  rw [abs_le]
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
