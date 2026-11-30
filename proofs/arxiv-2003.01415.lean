import OMAStatements.S_arxiv_2003_01415
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2003_01415

private lemma softTransform_bounds {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (c : C(X × X, ℝ)) (hc0 : ∀ p, 0 ≤ c p) (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg_cont : Continuous g) (a b : ℝ) (hga : ∀ y, a ≤ g y) (hgb : ∀ y, g y ≤ b)
    (x : X) :
    -b ≤ softTransform c μ g x ∧ softTransform c μ g x ≤ -a + sSup (range c) := by
  set M := sSup (range c)
  have hc_bdd : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
  have hc_le : ∀ p, c p ≤ M := fun p => le_csSup hc_bdd ⟨p, rfl⟩
  have hcont_y : Continuous (fun y => Real.exp (g y - c (x, y))) := by
    exact Real.continuous_exp.comp (hg_cont.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))
  have hint : Integrable (fun y => Real.exp (g y - c (x, y))) μ :=
    hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlo : Real.exp (a - M) ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ := by
    calc Real.exp (a - M)
        = ∫ _ : X, Real.exp (a - M) ∂μ := by simp [integral_const]
      _ ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ :=
          integral_mono (integrable_const _) hint fun y =>
            Real.exp_le_exp.mpr (sub_le_sub (hga y) (hc_le (x, y)))
  have hhi : ∫ y, Real.exp (g y - c (x, y)) ∂μ ≤ Real.exp b := by
    calc ∫ y, Real.exp (g y - c (x, y)) ∂μ
        ≤ ∫ _ : X, Real.exp b ∂μ :=
          integral_mono hint (integrable_const _) fun y =>
            Real.exp_le_exp.mpr (by linarith [hgb y, hc0 (x, y)])
      _ = Real.exp b := by simp [integral_const]
  have hpos : 0 < ∫ y, Real.exp (g y - c (x, y)) ∂μ :=
    lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : a - M ≤ Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log (∫ y, Real.exp (g y - c (x, y)) ∂μ) ≤ b := by
    simpa [Real.log_exp] using Real.log_le_log hpos hhi
  simp only [softTransform]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc0 μ ν _ _ f x
  set M := sSup (range c)
  have hc_bdd : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
  have hM_nonneg : 0 ≤ M := le_trans (hc0 (x, x)) (le_csSup hc_bdd ⟨(x, x), rfl⟩)
  have hf_lo : ∀ y, -‖f‖ ≤ f y := fun y =>
    (abs_le.mp (ContinuousMap.norm_coe_le_norm f y)).1
  have hf_hi : ∀ y, f y ≤ ‖f‖ := fun y =>
    (abs_le.mp (ContinuousMap.norm_coe_le_norm f y)).2
  have hg_bounds : ∀ y, -‖f‖ ≤ softTransform c μ f y ∧ softTransform c μ f y ≤ ‖f‖ + M := by
    intro y
    have hb := softTransform_bounds c hc0 μ f f.continuous (-‖f‖) ‖f‖ hf_lo hf_hi y
    simpa only [neg_neg] using hb
  have hint_cont : Continuous (fun z => ∫ y, Real.exp (f y - c (z, y)) ∂μ) := by
    refine continuous_of_dominated (bound := fun _ => Real.exp ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro z
      exact (Real.continuous_exp.comp
        (f.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · intro z
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith [hf_hi y, hc0 (z, y)])
    · refine Filter.Eventually.of_forall fun y => ?_
      exact Real.continuous_exp.comp
        (continuous_const.sub (c.continuous.comp (continuous_id.prodMk continuous_const)))
  have hint_ne : ∀ z, (∫ y, Real.exp (f y - c (z, y)) ∂μ) ≠ 0 := by
    intro z
    have hcont_y : Continuous (fun y => Real.exp (f y - c (z, y))) :=
      Real.continuous_exp.comp
        (f.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id)))
    have hint : Integrable (fun y => Real.exp (f y - c (z, y))) μ :=
      hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc_le : ∀ p, c p ≤ M := fun p => le_csSup hc_bdd ⟨p, rfl⟩
    have hlo : Real.exp (-‖f‖ - M) ≤ ∫ y, Real.exp (f y - c (z, y)) ∂μ := by
      calc Real.exp (-‖f‖ - M)
          = ∫ _ : X, Real.exp (-‖f‖ - M) ∂μ := by simp [integral_const]
        _ ≤ ∫ y, Real.exp (f y - c (z, y)) ∂μ :=
            integral_mono (integrable_const _) hint fun y =>
              Real.exp_le_exp.mpr (sub_le_sub (hf_lo y) (hc_le (z, y)))
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hlo)
  have hg_cont : Continuous (softTransform c μ f) :=
    (hint_cont.log hint_ne).neg
  have h2 := softTransform_bounds c hc0 ν (softTransform c μ f) hg_cont (-‖f‖) (‖f‖ + M)
    (fun y => (hg_bounds y).1) (fun y => (hg_bounds y).2) x
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, hM_nonneg]
