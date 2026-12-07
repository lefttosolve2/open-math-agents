import OMAStatements.S_mo_303813

open OMA.S_mo_303813
open MeasureTheory Filter
open scoped Topology

private lemma integral_P (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : Integrable F μ) (t : ℝ) :
    ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ := by
  have hm : Integrable (fun _ : ℝ => ∫ y, F y ∂μ) μ := integrable_const _
  have hsub : Integrable (fun x : ℝ => F x - ∫ y, F y ∂μ) μ :=
    hF.sub (integrable_const _)
  have hmul : Integrable (fun x : ℝ => Real.exp (-t) * (F x - ∫ y, F y ∂μ)) μ :=
    hsub.const_mul _
  calc
    ∫ x, P μ t F x ∂μ
        = ∫ x, ((∫ y, F y ∂μ) + Real.exp (-t) * (F x - ∫ y, F y ∂μ)) ∂μ := by
          simp only [P]
    _ = ∫ x, (∫ y, F y ∂μ) ∂μ
          + ∫ x, Real.exp (-t) * (F x - ∫ y, F y ∂μ) ∂μ := by
          rw [integral_add hm hmul]
    _ = (∫ y, F y ∂μ) + Real.exp (-t) * ∫ x, (F x - ∫ y, F y ∂μ) ∂μ := by
          rw [integral_const_mul]
          simp
    _ = (∫ y, F y ∂μ) + Real.exp (-t) * ((∫ y, F y ∂μ) - (∫ y, F y ∂μ)) := by
          rw [integral_sub hF (integrable_const _)]
          simp
    _ = ∫ x, F x ∂μ := by ring

private lemma P_comp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : Integrable F μ) (s t x : ℝ) :
    P μ s (P μ t F) x = P μ (s + t) F x := by
  have h_int : ∫ y, P μ t F y ∂μ = ∫ y, F y ∂μ := integral_P μ hF t
  have h_exp : Real.exp (-s) * Real.exp (-t) = Real.exp (-(s + t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (∫ y, P μ t F y ∂μ)
      + Real.exp (-s) * (P μ t F x - ∫ y, P μ t F y ∂μ)
      = P μ (s + t) F x
  rw [h_int]
  simp only [P]
  rw [← h_exp]
  ring

private lemma P_zero (μ : Measure ℝ) (F : ℝ → ℝ) (x : ℝ) :
    P μ 0 F x = F x := by
  simp only [P, neg_zero, Real.exp_zero, one_mul]
  ring

private lemma P_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t x : ℝ) :
    P μ t (fun _ => (1 : ℝ)) x = 1 := by
  have h : (∫ y : ℝ, (1 : ℝ) ∂μ) = 1 := by simp
  simp [P, h]

private lemma P_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : Integrable F μ) (hF_nonneg : ∀ x, 0 ≤ F x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ P μ t F x := by
  have hm_nonneg : 0 ≤ ∫ y, F y ∂μ := integral_nonneg (fun y => hF_nonneg y)
  have hc_nonneg : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
  have hc_le : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_expr :
      P μ t F x =
        (1 - Real.exp (-t)) * (∫ y, F y ∂μ) + Real.exp (-t) * F x := by
    simp only [P]
    ring
  rw [h_expr]
  exact add_nonneg
    (mul_nonneg (by linarith) hm_nonneg)
    (mul_nonneg hc_nonneg (hF_nonneg x))

private lemma hasDerivAt_P (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : BoundedContinuousFunction ℝ ℝ) (x t : ℝ) :
    HasDerivAt (fun u : ℝ => P μ u F x) (-correction μ t F x) t := by
  change HasDerivAt
    (fun u : ℝ => (∫ y, F y ∂μ) + Real.exp (-u) * (F x - ∫ y, F y ∂μ))
    (-(Real.exp (-t) * (F x - ∫ y, F y ∂μ))) t
  have h_neg : HasDerivAt (fun u : ℝ => -u) (-1) t := by
    have h := (hasDerivAt_id t).const_mul (-1 : ℝ)
    simpa using h
  have h_exp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    have h := h_neg.exp
    convert h using 1
    ring
  have h := (h_exp.mul_const (F x - ∫ y, F y ∂μ)).const_add (∫ y, F y ∂μ)
  have hderiv : (-Real.exp (-t)) * (F x - ∫ y, F y ∂μ)
      = -(Real.exp (-t) * (F x - ∫ y, F y ∂μ)) := by ring
  rw [hderiv] at h
  exact h

private lemma tendsto_correction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : BoundedContinuousFunction ℝ ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ => correction μ t F x) atTop (𝓝 0) := by
  have h_exp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h_const : Tendsto (fun _ : ℝ => (F x - ∫ y, F y ∂μ)) atTop
      (𝓝 (F x - ∫ y, F y ∂μ)) := tendsto_const_nhds
  have h := h_exp.mul h_const
  simpa [correction] using h

private lemma P_sub_correction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : BoundedContinuousFunction ℝ ℝ) (t x : ℝ) :
    |P μ t F x - (∫ y, F y ∂μ) - correction μ t F x| = 0 := by
  have h : P μ t F x - (∫ y, F y ∂μ) - correction μ t F x = 0 := by
    simp only [P, correction]
    ring
  rw [h]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ hμ
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF t
    exact integral_P μ hF t
  · intro F hF s t x
    exact P_comp μ hF s t x
  · intro F x
    exact P_zero μ F x
  · intro t x
    exact P_one μ t x
  · intro F hF hnonneg t ht x
    exact P_nonneg μ hF hnonneg ht x
  · intro F x t
    exact hasDerivAt_P μ F x t
  · intro F x
    exact tendsto_correction μ F x
  · intro F t x
    exact P_sub_correction μ F t x
