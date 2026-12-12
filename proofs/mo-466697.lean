import OMAStatements.S_mo_466697

open MeasureTheory Set
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  have ht : ∀ᵐ t ∂ν, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have h0 := energy 0 ⟨le_rfl, hT.le⟩
  have hu0 := hu 0 ⟨le_rfl, hT.le⟩
  simp only [Ioc_self, setIntegral_empty, add_zero] at hu0
  rw [hu0] at h0
  have hsq : Integrable (fun s => ‖v s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hn : 0 ≤ᵐ[ν] fun s => ‖v s‖ ^ 2 :=
    Filter.Eventually.of_forall fun s => sq_nonneg _
  have he : (∫ s in Ioc 0 T, ‖v s‖ ^ 2) = 0 :=
    le_antisymm (by linarith only [h0]) (integral_nonneg_of_ae hn)
  have hv0 : ∀ᵐ t ∂ν, v t = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hsq).mp he] with t h
    simpa using h
  have hc : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t h
    have hv' : v =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right h.2) le_rfl)) hv0
    rw [hu t h, integral_congr_ae hv']
    simp
  refine ⟨hv0, hc, ?_⟩
  intro F
  obtain ⟨C, hC⟩ := hb
  let a := fun x => -(1 / 2 : ℝ) * (∑ i, ‖G u₀ x i‖ ^ 2)
  let B := fun t x => a x * θ' t x
  have ha : Integrable (fun p : ℝ × M => a p.2) (ν.prod μ) :=
    (hg.const_mul (-(1 / 2 : ℝ))).comp_snd ν
  have hp : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ht
  have hi : Integrable (Function.uncurry B) (ν.prod μ) := by
    refine (ha.norm.mul_const C).mono' (ha.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [hp] with p h
    change ‖a p.2 * θ' p.1 p.2‖ ≤ ‖a p.2‖ * C
    rw [norm_mul, Real.norm_eq_abs (θ' _ _)]
    exact mul_le_mul_of_nonneg_left (hC _ h _) (norm_nonneg _)
  have hFB : Function.uncurry F =ᵐ[ν.prod μ] Function.uncurry B := by
    have hvp : ∀ᵐ p ∂ν.prod μ, v p.1 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hv0
    have hx : ∀ᵐ p ∂ν.prod μ, (0 : Lp E 2 μ) p.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero E 2 μ)
    filter_upwards [hp, hvp, hx] with p ht' hvt hx'
    change F p.1 p.2 = B p.1 p.2
    simp only [F, B, a, hc _ ⟨ht'.1.le, ht'.2⟩, hvt, hx']
    simp
  refine ⟨hi.congr hFB.symm, ?_⟩
  change (∫ t, ∫ x, F t x ∂μ ∂ν) = 0
  calc
    _ = ∫ t, ∫ x, B t x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hFB] with t h
      exact integral_congr_ae h
    _ = ∫ x, ∫ t, B t x ∂ν ∂μ := integral_integral_swap hi
    _ = 0 := by
      suffices h : ∀ x, (∫ t, B t x ∂ν) = 0 by simp [h]
      intro x
      have hj : IntervalIntegrable (fun t => θ' t x) volume 0 T := by
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        refine (integrable_const (μ := ν) C).mono' ?_ ?_
        · exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        · filter_upwards [ht] with t h
          exact hC t h x
      have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => θ t x) (by rw [uIcc_of_le hT.le]; exact hd x) hj
      rw [intervalIntegral.integral_of_le hT.le, (hz x).1, (hz x).2, sub_zero] at hf
      change (∫ t in Ioc 0 T, a x * θ' t x) = 0
      rw [integral_const_mul, hf, mul_zero]
