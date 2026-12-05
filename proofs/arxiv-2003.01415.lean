import OMAStatements.S_arxiv_2003_01415
import Mathlib

/-!
Write C for the supremum of the cost. If a ≤ φ ≤ b and exp ∘ φ is integrable for a probability
measure, then the logarithm of its integral lies in [a, b]. The inner transform therefore lies in
[-‖f‖, ‖f‖ + C], so the exponent of the outer transform lies in [-(‖f‖ + C), ‖f‖ + C]. If the outer
integrand is integrable the bound follows; otherwise the integral is 0 and the value is 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have hbdd : BddAbove (Set.range c) := (isCompact_range c.continuous).bddAbove
  have hcC : ∀ z, c z ≤ sSup (Set.range c) := fun z => le_csSup hbdd (Set.mem_range_self z)
  have hC0 : 0 ≤ sSup (Set.range c) := le_trans (hc (x, x)) (hcC (x, x))
  have hf : ∀ y, -‖f‖ ≤ f y ∧ f y ≤ ‖f‖ := by
    intro y
    have h := f.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h
  have key : ∀ (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
      (φ : X → ℝ) (a b : ℝ), (∀ y, a ≤ φ y) → (∀ y, φ y ≤ b) →
      MeasureTheory.Integrable (fun y => Real.exp (φ y)) m →
      a ≤ Real.log (∫ y, Real.exp (φ y) ∂m) ∧ Real.log (∫ y, Real.exp (φ y) ∂m) ≤ b := by
    intro m _ φ a b ha hb hi
    have h1 : Real.exp a ≤ ∫ y, Real.exp (φ y) ∂m := by
      have h := MeasureTheory.integral_mono (MeasureTheory.integrable_const (Real.exp a)) hi
        (fun y => Real.exp_le_exp.mpr (ha y))
      simpa using h
    have h2 : ∫ y, Real.exp (φ y) ∂m ≤ Real.exp b := by
      have h := MeasureTheory.integral_mono hi (MeasureTheory.integrable_const (Real.exp b))
        (fun y => Real.exp_le_exp.mpr (hb y))
      simpa using h
    have hpos := lt_of_lt_of_le (Real.exp_pos a) h1
    exact ⟨(Real.le_log_iff_exp_le hpos).mpr h1, (Real.log_le_iff_le_exp hpos).mpr h2⟩
  have hinner : ∀ x', -‖f‖ ≤ OMA.S_arxiv_2003_01415.softTransform c μ f x' ∧
      OMA.S_arxiv_2003_01415.softTransform c μ f x' ≤ ‖f‖ + sSup (Set.range c) := by
    intro x'
    have hcont : Continuous (fun y => Real.exp (f y - c (x', y))) := by fun_prop
    have hi : MeasureTheory.Integrable (fun y => Real.exp (f y - c (x', y))) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨h1, h2⟩ := key μ (fun y => f y - c (x', y)) (-‖f‖ - sSup (Set.range c)) ‖f‖
      (fun y => by linarith [(hf y).1, hcC (x', y)]) (fun y => by linarith [(hf y).2, hc (x', y)]) hi
    unfold OMA.S_arxiv_2003_01415.softTransform
    constructor <;> linarith
  show |-Real.log (∫ y, Real.exp (OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y)) ∂ν)|
    ≤ ‖f‖ + 2 * sSup (Set.range c)
  by_cases hint : MeasureTheory.Integrable
      (fun y => Real.exp (OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y))) ν
  · obtain ⟨h1, h2⟩ := key ν (fun y => OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y))
      (-(‖f‖ + sSup (Set.range c))) (‖f‖ + sSup (Set.range c))
      (fun y => by linarith [(hinner y).1, hcC (x, y)])
      (fun y => by linarith [(hinner y).2, hc (x, y)]) hint
    rw [abs_le]
    constructor <;> linarith
  · rw [MeasureTheory.integral_undef hint, Real.log_zero, neg_zero, abs_zero]
    linarith [norm_nonneg f]
