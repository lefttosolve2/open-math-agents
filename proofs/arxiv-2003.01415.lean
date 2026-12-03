import OMAStatements.S_arxiv_2003_01415

namespace OMA.P_arxiv_2003_01415

open OMA.S_arxiv_2003_01415 MeasureTheory Set

private lemma softTransform_bound {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (c : C(X × X, ℝ)) (hc_nn : ∀ p, 0 ≤ c p) (μ : Measure X) [IsProbabilityMeasure μ]
    (g : C(X, ℝ)) (B : ℝ) (hB : ∀ y, |g y| ≤ B) (x : X) :
    |softTransform c μ g x| ≤ B + sSup (range c) := by
  let M : ℝ := sSup (range c)
  have hbdd : BddAbove (range c) := (isCompact_univ.image c.continuous).bddAbove.mono
    (by rintro _ ⟨p, rfl⟩; exact ⟨p, Set.mem_univ p, rfl⟩)
  have hc_le : ∀ p : X × X, c p ≤ M := fun p => le_csSup hbdd ⟨p, rfl⟩
  have hM_nn : 0 ≤ M := (hc_nn (x, x)).trans (hc_le (x, x))
  have hint : Integrable (fun y : X => Real.exp (g y - c (x, y))) μ :=
    (Real.continuous_exp.comp
      (g.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlow : ∀ y : X, Real.exp (-(B + M)) ≤ Real.exp (g y - c (x, y)) := by
    intro y
    apply Real.exp_le_exp.mpr
    have hgy : -B ≤ g y := (abs_le.mp (hB y)).1
    have hcy : c (x, y) ≤ M := hc_le (x, y)
    linarith
  have hhigh : ∀ y : X, Real.exp (g y - c (x, y)) ≤ Real.exp B := by
    intro y
    apply Real.exp_le_exp.mpr
    have hgy : g y ≤ B := (abs_le.mp (hB y)).2
    have hcy : 0 ≤ c (x, y) := hc_nn (x, y)
    linarith
  have hint_low : Real.exp (-(B + M)) ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ := by
    calc
      Real.exp (-(B + M)) = ∫ _ : X, Real.exp (-(B + M)) ∂μ := by simp
      _ ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ :=
        integral_mono (integrable_const _) hint hlow
  have hint_high : (∫ y, Real.exp (g y - c (x, y)) ∂μ) ≤ Real.exp B := by
    calc
      (∫ y, Real.exp (g y - c (x, y)) ∂μ) ≤ ∫ _ : X, Real.exp B ∂μ :=
        integral_mono hint (integrable_const _) hhigh
      _ = Real.exp B := by simp
  have hint_pos : 0 < ∫ y, Real.exp (g y - c (x, y)) ∂μ :=
    lt_of_lt_of_le (Real.exp_pos _) hint_low
  have hlog_low : -(B + M) ≤ Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) := by
    have := Real.log_le_log (Real.exp_pos _) hint_low
    rwa [Real.log_exp] at this
  have hlog_high : Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) ≤ B := by
    have := Real.log_le_log hint_pos hint_high
    rwa [Real.log_exp] at this
  unfold softTransform
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_softTransform {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (c : C(X × X, ℝ)) (hc_nn : ∀ p, 0 ≤ c p) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : C(X, ℝ)) :
    Continuous (softTransform c μ f) := by
  have hcont_int : Continuous (fun x : X => ∫ y, Real.exp (f y - c (x, y)) ∂μ) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : X => Real.exp ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro x
      exact (Real.continuous_exp.comp
        (f.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · intro x
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hfy : f y ≤ ‖f‖ := (abs_le.mp (by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y)).2
      have hcy : 0 ≤ c (x, y) := hc_nn (x, y)
      linarith
    · refine Filter.Eventually.of_forall fun y => ?_
      exact Real.continuous_exp.comp
        (continuous_const.sub (c.continuous.comp (continuous_id.prodMk continuous_const)))
  have hpos : ∀ x : X, (∫ y, Real.exp (f y - c (x, y)) ∂μ) ≠ 0 := by
    intro x
    let M : ℝ := sSup (range c)
    have hbdd : BddAbove (range c) := (isCompact_univ.image c.continuous).bddAbove.mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨p, Set.mem_univ p, rfl⟩)
    have hint : Integrable (fun y : X => Real.exp (f y - c (x, y))) μ :=
      (Real.continuous_exp.comp
        (f.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlow : Real.exp (-(‖f‖ + M)) ≤ ∫ y, Real.exp (f y - c (x, y)) ∂μ := by
      calc
        Real.exp (-(‖f‖ + M)) = ∫ _ : X, Real.exp (-(‖f‖ + M)) ∂μ := by simp
        _ ≤ ∫ y, Real.exp (f y - c (x, y)) ∂μ := by
          refine integral_mono (integrable_const _) hint fun y => ?_
          apply Real.exp_le_exp.mpr
          have hfy : -‖f‖ ≤ f y := (abs_le.mp (by
            simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y)).1
          have hcy : c (x, y) ≤ M := le_csSup hbdd ⟨(x, y), rfl⟩
          linarith
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hlow)
  exact (hcont_int.log hpos).neg

theorem solution :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (c : C(X × X, ℝ)) (_ : ∀ x, 0 ≤ c x) (μ ν : Measure X)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : C(X, ℝ)) (x : X),
      |softTransform c ν (softTransform c μ f) x| ≤ ‖f‖ + 2 * sSup (range c) := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  let g : C(X, ℝ) := ⟨softTransform c μ f, continuous_softTransform c hc μ f⟩
  have hg_bound : ∀ y : X, |g y| ≤ ‖f‖ + sSup (range c) := fun y =>
    softTransform_bound c hc μ f ‖f‖
      (fun z => by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z) y
  have h2 := softTransform_bound c hc ν g (‖f‖ + sSup (range c)) hg_bound x
  change |softTransform c ν (softTransform c μ f) x| ≤ ‖f‖ + sSup (range c) + sSup (range c) at h2
  linarith

end OMA.P_arxiv_2003_01415

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := OMA.P_arxiv_2003_01415.solution
