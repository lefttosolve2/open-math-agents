import OMAStatements.S_mo_41855
import Mathlib
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace OMA.S_mo_41855

theorem dens_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : α → ℝ) :
    stationaryLaw μ q = μ.withDensity (fun x => ((q x / normalizer μ q).toNNReal : ℝ≥0∞)) := rfl

theorem part1 {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : α → ℝ)
    (hq : Measurable q) (hqi : Integrable q μ) (hpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) :
    IsProbabilityMeasure (stationaryLaw μ q) ∧
      ∀ (f : α → ℝ), Integrable f μ →
        Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
        (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  set Z := normalizer μ q with hZdef
  have hm : AEMeasurable (fun x => (q x / Z).toNNReal) μ :=
    (hq.div_const Z).real_toNNReal.aemeasurable
  refine ⟨⟨?_⟩, fun f hf => ⟨?_, ?_⟩⟩
  · rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hqi.div_const Z)
        (hpos.mono fun x hx => (div_pos hx hZ).le)]
    rw [integral_div, show (∫ a, q a ∂μ) = Z from rfl, div_self hZ.ne', ENNReal.ofReal_one]
  · rw [dens_eq, integrable_withDensity_iff_integrable_smul₀ hm]
    refine ((hf.div_const Z)).congr ?_
    filter_upwards [hpos] with x hx
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_pos hx hZ).le]
    field_simp
  · rw [dens_eq, integral_withDensity_eq_integral_toReal_smul₀ hm.coe_nnreal_ennreal (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with x hx
    simp only [ENNReal.coe_toReal, smul_eq_mul, Real.coe_toNNReal _ (div_pos hx hZ).le]
    field_simp

end OMA.S_mo_41855

open OMA.S_mo_41855 in
/-- Importance sampling identities: the normalized density q/Z gives a probability measure under which f/q integrates to (∫f)/Z, so scaled and self-normalized sample means converge to ∫f; and the only (v, π) representing ∫·dμ is v = μ(univ), π = μ/μ(univ). -/
theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  refine ⟨fun μ q hq hqi hpos hZ => ?_, ?_⟩
  · obtain ⟨hP, hint⟩ := part1 μ q hq hqi hpos hZ
    set Z := normalizer μ q with hZdef
    refine ⟨hP, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hint f hf
    refine ⟨h1, h2, ?_, h1.const_mul Z, ?_, fun sample hs => ⟨?_, fun r hr hr1 hsr => ?_⟩⟩
    · filter_upwards [hpos] with x hx
      field_simp
    · rw [integral_const_mul, h2]; field_simp
    · have := hs.const_mul Z
      rw [h2, mul_div_cancel₀ _ hZ.ne'] at this
      exact this
    · rw [(hint r hr).2, hr1] at hsr
      have hlim : (0 : ℝ) < 1 / Z := by positivity
      refine ⟨hsr.eventually (lt_mem_nhds hlim), ?_⟩
      have := hs.div hsr hlim.ne'
      rw [h2, show (∫ x, f x ∂μ) / Z / (1 / Z) = ∫ x, f x ∂μ by field_simp] at this
      exact this
  · intro μ _ hμ π _ v
    set c := μ.real univ with hc
    have hst : stationaryLaw μ (fun _ => (1 : ℝ)) = ENNReal.ofReal (1 / c) • μ := by
      rw [stationaryLaw, normalizer, integral_const, smul_eq_mul, mul_one, ← hc,
        withDensity_const]
    rw [hst]
    constructor
    · intro h
      have hv : c = v := by
        have := h (fun _ => 1) (integrable_const _)
        simpa [integral_const, hc] using this
      refine ⟨hv.symm, ?_⟩
      ext s hs
      have hi := h (s.indicator 1) (by exact (integrable_const (1 : ℝ)).indicator hs)
      rw [integral_indicator_one hs, integral_indicator_one hs, ← hv] at hi
      rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top π s),
        ← ofReal_measureReal (measure_ne_top μ s), ← ENNReal.ofReal_mul (by positivity), hi]
      congr 1
      field_simp
    · rintro ⟨rfl, hπ⟩ f hf
      rw [hπ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp
