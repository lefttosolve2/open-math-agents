import OMAStatements.S_mo_363511
import Mathlib

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

theorem OMA.mo363511_nonneg (t : ℝ) (ht : 0 < t) (s : ℝ≥0) :
    0 ≤ OMA.S_mo_363511.differenceKernel t s := by
  unfold OMA.S_mo_363511.differenceKernel
  apply div_nonneg _ ht.le
  have h1 : Real.exp (-t * (s : ℝ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := s.coe_nonneg
    nlinarith
  linarith

theorem OMA.mo363511_le (t : ℝ) (ht : 0 < t) (s : ℝ≥0) :
    OMA.S_mo_363511.differenceKernel t s ≤ s := by
  unfold OMA.S_mo_363511.differenceKernel
  rw [div_le_iff₀ ht]
  have := Real.add_one_le_exp (-t * (s : ℝ))
  linarith

theorem OMA.mo363511_le_inv (t : ℝ) (ht : 0 < t) (s : ℝ≥0) :
    OMA.S_mo_363511.differenceKernel t s ≤ 1 / t := by
  unfold OMA.S_mo_363511.differenceKernel
  apply div_le_div_of_nonneg_right _ ht.le
  have := Real.exp_pos (-t * (s : ℝ))
  linarith

theorem OMA.mo363511_cont (t : ℝ) :
    Continuous (fun s : ℝ≥0 => OMA.S_mo_363511.differenceKernel t s) := by
  unfold OMA.S_mo_363511.differenceKernel
  fun_prop

theorem OMA.mo363511_tendsto (s : ℝ≥0) :
    Tendsto (fun t : ℝ => OMA.S_mo_363511.differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s : ℝ))) (s : ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * (s : ℝ)) (-(s : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (s : ℝ)
    have h2 := (h1.exp).const_sub 1
    simpa using h2
  have h3 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  refine h3.congr' ?_
  filter_upwards with t
  rw [slope_def_field]
  simp [OMA.S_mo_363511.differenceKernel]

theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB2 hle
  have hcoe_meas : Measurable (fun s : ℝ≥0 => (s : ℝ)) := NNReal.continuous_coe.measurable
  -- Step 1: the first moment of μB is finite
  have hB1 : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hB2)
      hcoe_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    have h0 := s.coe_nonneg
    rw [Real.norm_of_nonneg h0]
    simp only [Pi.add_apply]
    nlinarith
  have hC0 : 0 ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μB := integral_nonneg fun s => s.coe_nonneg
  -- Step 2: the kernels are integrable and their μA-integrals are bounded
  have hint : ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ), 0 < t →
      Integrable (fun s : ℝ≥0 => OMA.S_mo_363511.differenceKernel t s) μ := by
    intro μ _ t ht
    refine Integrable.mono' (integrable_const (1 / t))
      (OMA.mo363511_cont t).aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_of_nonneg (OMA.mo363511_nonneg t ht s)]
    exact OMA.mo363511_le_inv t ht s
  have hA_le : ∀ t : ℝ, 0 < t →
      ∫ s, OMA.S_mo_363511.differenceKernel t s ∂μA ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μB := by
    intro t ht
    refine (hle t ht).trans ?_
    exact integral_mono (hint μB t ht) hB1 fun s => OMA.mo363511_le t ht s
  -- Step 3: Fatou
  have hfatou : ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA
      ≤ ENNReal.ofReal (∫ s : ℝ≥0, (s : ℝ) ∂μB) := by
    have h1 : ∀ s : ℝ≥0,
        liminf (fun t : ℝ => ENNReal.ofReal (OMA.S_mo_363511.differenceKernel t s)) (𝓝[>] 0)
          = ENNReal.ofReal (s : ℝ) := by
      intro s
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (OMA.mo363511_tendsto s)).liminf_eq
    calc ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA
        = ∫⁻ s : ℝ≥0, liminf
            (fun t : ℝ => ENNReal.ofReal (OMA.S_mo_363511.differenceKernel t s)) (𝓝[>] 0) ∂μA := by
          simp_rw [h1]
      _ ≤ liminf (fun t : ℝ =>
            ∫⁻ s : ℝ≥0, ENNReal.ofReal (OMA.S_mo_363511.differenceKernel t s) ∂μA) (𝓝[>] 0) :=
          lintegral_liminf_le fun t =>
            ENNReal.measurable_ofReal.comp (OMA.mo363511_cont t).measurable
      _ ≤ ENNReal.ofReal (∫ s : ℝ≥0, (s : ℝ) ∂μB) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : (0 : ℝ) < t := ht
          rw [← ofReal_integral_eq_lintegral_ofReal (hint μA t ht')
            (ae_of_all _ fun s => OMA.mo363511_nonneg t ht' s)]
          exact ENNReal.ofReal_le_ofReal (hA_le t ht')
  have hA1 : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    refine ⟨hcoe_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => s.coe_nonneg)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hA1, ?_, ?_⟩
  · -- Step 4: dominated convergence
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ)) ?_ ?_ hA1 ?_
    · exact Eventually.of_forall fun t => (OMA.mo363511_cont t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      refine ae_of_all _ fun s => ?_
      rw [Real.norm_of_nonneg (OMA.mo363511_nonneg t ht' s)]
      exact OMA.mo363511_le t ht' s
    · exact ae_of_all _ fun s => OMA.mo363511_tendsto s
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => s.coe_nonneg)
      hcoe_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hfatou
