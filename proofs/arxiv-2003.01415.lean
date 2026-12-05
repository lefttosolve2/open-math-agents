import OMAStatements.S_arxiv_2003_01415
import Mathlib

lemma OMA.aux_softbound {X : Type} [MeasurableSpace X] (ρ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure ρ] (h : X → ℝ) (a b : ℝ)
    (hab : ∀ y, a ≤ h y ∧ h y ≤ b) :
    (-Real.log (∫ y, Real.exp (h y) ∂ρ) = 0) ∨
      (-b ≤ -Real.log (∫ y, Real.exp (h y) ∂ρ) ∧
        -Real.log (∫ y, Real.exp (h y) ∂ρ) ≤ -a) := by
  by_cases hint : MeasureTheory.Integrable (fun y => Real.exp (h y)) ρ
  · right
    have h1 : Real.exp a ≤ ∫ y, Real.exp (h y) ∂ρ := by
      have := MeasureTheory.integral_mono (μ := ρ)
        (MeasureTheory.integrable_const (Real.exp a)) hint
        (fun y => Real.exp_le_exp.mpr (hab y).1)
      simpa using this
    have h2 : ∫ y, Real.exp (h y) ∂ρ ≤ Real.exp b := by
      have := MeasureTheory.integral_mono (μ := ρ) hint
        (MeasureTheory.integrable_const (Real.exp b))
        (fun y => Real.exp_le_exp.mpr (hab y).2)
      simpa using this
    have hpos : 0 < ∫ y, Real.exp (h y) ∂ρ := lt_of_lt_of_le (Real.exp_pos a) h1
    have h3 : a ≤ Real.log (∫ y, Real.exp (h y) ∂ρ) :=
      (Real.le_log_iff_exp_le hpos).mpr h1
    have h4 : Real.log (∫ y, Real.exp (h y) ∂ρ) ≤ b :=
      (Real.log_le_iff_le_exp hpos).mpr h2
    constructor <;> linarith
  · left
    rw [MeasureTheory.integral_undef hint, Real.log_zero, neg_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have hbdd : BddAbove (Set.range c) := (isCompact_range c.continuous).bddAbove
  have hK : ∀ z, c z ≤ sSup (Set.range c) := fun z =>
    le_csSup hbdd (Set.mem_range_self z)
  have hK0 : 0 ≤ sSup (Set.range c) := le_trans (hc (x, x)) (hK (x, x))
  have hf : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    have := ContinuousMap.norm_coe_le_norm f y
    rwa [Real.norm_eq_abs] at this
  have hn : 0 ≤ ‖f‖ := norm_nonneg f
  have hg : ∀ x', -‖f‖ ≤ OMA.S_arxiv_2003_01415.softTransform c μ f x' ∧
      OMA.S_arxiv_2003_01415.softTransform c μ f x' ≤ ‖f‖ + sSup (Set.range c) := by
    intro x'
    have := OMA.aux_softbound μ (fun y => f y - c (x', y))
      (-‖f‖ - sSup (Set.range c)) ‖f‖ (fun y => by
        have h1 := abs_le.mp (hf y)
        have h2 := hc (x', y)
        have h3 := hK (x', y)
        constructor <;> linarith)
    unfold OMA.S_arxiv_2003_01415.softTransform
    rcases this with h0 | ⟨h1, h2⟩
    · rw [h0]; constructor <;> linarith
    · constructor <;> linarith
  have := OMA.aux_softbound ν
    (fun y => OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y))
    (-‖f‖ - sSup (Set.range c)) (‖f‖ + sSup (Set.range c)) (fun y => by
      have h1 := hg y
      have h2 := hc (x, y)
      have h3 := hK (x, y)
      constructor <;> linarith)
  have key : OMA.S_arxiv_2003_01415.softTransform c ν
      (OMA.S_arxiv_2003_01415.softTransform c μ f) x =
      -Real.log (∫ y, Real.exp
        (OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y)) ∂ν) := rfl
  rw [key, abs_le]
  rcases this with h0 | ⟨h1, h2⟩
  · rw [h0]; constructor <;> linarith
  · constructor <;> linarith
