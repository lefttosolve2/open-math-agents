import OMAStatements.S_mo_363511

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace OMA.Aux
open OMA.S_mo_363511

lemma dk_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : 0 ≤ differenceKernel t s := by
  unfold differenceKernel
  apply div_nonneg _ ht.le
  have : Real.exp (-t * (s:ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := (NNReal.coe_nonneg s); nlinarith
  linarith

lemma dk_le {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : differenceKernel t s ≤ s := by
  unfold differenceKernel
  rw [div_le_iff₀ ht]
  have := Real.add_one_le_exp (-t * (s:ℝ))
  nlinarith

lemma dk_cont (t : ℝ) : Continuous (fun s : ℝ≥0 => differenceKernel t s) := by
  unfold differenceKernel; fun_prop

lemma dk_tendsto (s : ℝ≥0) :
    Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s:ℝ)) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t * (s:ℝ))) (Real.exp (-0 * (s:ℝ)) * (-(s:ℝ))) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).neg.mul_const (s:ℝ)).exp
    simpa using this
  have := h.tendsto_slope_zero_right.neg
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_neg, one_mul, neg_neg, zero_add, smul_eq_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold differenceKernel
  field_simp
  ring

lemma dk_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => differenceKernel t s) μ := by
  refine Integrable.mono' (integrable_const (1/t)) (dk_cont t).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun s => ?_)
  rw [Real.norm_of_nonneg (dk_nonneg ht s)]
  unfold differenceKernel
  apply div_le_div_of_nonneg_right _ ht.le
  have := Real.exp_pos (-t * (s:ℝ)); linarith

end OMA.Aux

open OMA.Aux OMA.S_mo_363511 in
theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ h2 hle
  have hB : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine Integrable.mono' ((integrable_const (1:ℝ)).add h2) (by fun_prop) ?_
    refine Eventually.of_forall (fun s => ?_)
    show ‖(s:ℝ)‖ ≤ 1 + (s:ℝ)^2
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg s)]
    nlinarith [sq_nonneg ((s:ℝ) - 1)]
  have hbd : ∀ t, 0 < t → (∫ s, differenceKernel t s ∂μA) ≤ ∫ s, (s:ℝ) ∂μB := fun t ht =>
    (hle t ht).trans (integral_mono (dk_int μB ht) hB (fun s => dk_le ht s))
  -- Fatou
  have hA : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall (fun s => (NNReal.coe_nonneg s)))]
    set u : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
    have hu : ∀ n, 0 < u n := fun n => by positivity
    have hlim : ∀ s : ℝ≥0, Tendsto (fun n => ENNReal.ofReal (differenceKernel (u n) s)) atTop
        (𝓝 (ENNReal.ofReal (s:ℝ))) := by
      intro s
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((dk_tendsto s).comp ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Eventually.of_forall (fun n => hu n)
    have hF := lintegral_liminf_le (μ := μA) (u := atTop)
      (f := fun n s => ENNReal.ofReal (differenceKernel (u n) s))
      (fun n => ENNReal.measurable_ofReal.comp (dk_cont (u n)).measurable)
    simp only [fun s => (hlim s).liminf_eq] at hF
    have hk : ∀ n, ∫⁻ s, ENNReal.ofReal (differenceKernel (u n) s) ∂μA
        ≤ ENNReal.ofReal (∫ s, (s:ℝ) ∂μB) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (dk_int μA (hu n))
        (Eventually.of_forall (fun s => dk_nonneg (hu n) s))]
      exact ENNReal.ofReal_le_ofReal (hbd _ (hu n))
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ s, (s:ℝ) ∂μB)) (hF.trans ?_)
    exact Filter.liminf_le_of_frequently_le' (Frequently.of_forall hk)
  have hT : Tendsto (fun t => ∫ s, differenceKernel t s ∂μA) (𝓝[>] 0) (𝓝 (∫ s, (s : ℝ) ∂μA)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => (s:ℝ)) ?_ ?_ hA ?_
    · exact Eventually.of_forall (fun t => (dk_cont t).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall (fun s => by
        rw [Real.norm_of_nonneg (dk_nonneg ht s)]; exact dk_le ht s)
    · exact Eventually.of_forall dk_tendsto
  refine ⟨hA, hT, ?_⟩
  refine le_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbd t ht
