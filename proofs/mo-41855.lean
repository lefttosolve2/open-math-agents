import OMAStatements.S_mo_41855

open OMA.S_mo_41855 Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.P_mo_41855

variable {α : Type*} [MeasurableSpace α]

lemma law_probability (μ : Measure α) (q : α → ℝ) (hq : Integrable q μ)
    (hpos : ∀ᵐ x ∂μ, 0 < q x) (hz : 0 < normalizer μ q) :
    IsProbabilityMeasure (stationaryLaw μ q) := by
  constructor
  rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hq.div_const (normalizer μ q))
    (hpos.mono fun x hx => (div_pos hx hz).le)]
  rw [integral_div, ← normalizer, div_self hz.ne', ENNReal.ofReal_one]

lemma law_weight (μ : Measure α) (q f : α → ℝ) (hq : Measurable q)
    (hpos : ∀ᵐ x ∂μ, 0 < q x) (hz : 0 < normalizer μ q) (hf : Integrable f μ) :
    Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
    (∫ x, f x / q x ∂stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  have hm : Measurable (fun x => ENNReal.ofReal (q x / normalizer μ q)) :=
    (hq.div_const _).ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (q x / normalizer μ q) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (q x / normalizer μ q)).toReal • (f x / q x)) =ᵐ[μ]
      (fun x => f x / normalizer μ q) := by
    filter_upwards [hpos] with x hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_pos hx hz).le]
    field_simp [hx.ne', hz.ne']
  constructor
  · rw [stationaryLaw, integrable_withDensity_iff_integrable_smul' hm ht, integrable_congr he]
    exact hf.div_const _
  · rw [stationaryLaw, integral_withDensity_eq_integral_toReal_smul hm ht,
      integral_congr_ae he, integral_div]

end OMA.P_mo_41855

open OMA.P_mo_41855

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  constructor
  · intro μ q hqm hqi hpos hz
    refine ⟨law_probability μ q hqi hpos hz, ?_⟩
    intro f hf
    obtain ⟨hfi, hfe⟩ := law_weight μ q f hqm hpos hz hf
    have hcancel (a : ℝ) : normalizer μ q * (a / normalizer μ q) = a := by
      field_simp [hz.ne']
    refine ⟨hfi, hfe, ?_, hfi.const_mul _, ?_, ?_⟩
    · filter_upwards [hpos] with x hx
      field_simp [hz.ne', hx.ne']
    · rw [integral_const_mul, hfe, hcancel]
    · intro sample hlim
      rw [hfe] at hlim
      refine ⟨?_, ?_⟩
      · simpa only [hcancel] using hlim.const_mul (normalizer μ q)
      · intro r hr hrone hrlim
        rw [(law_weight μ q r hqm hpos hz hr).2, hrone] at hrlim
        have hrpos : 0 < 1 / normalizer μ q := div_pos one_pos hz
        refine ⟨hrlim.eventually_const_lt hrpos, ?_⟩
        have he (a : ℝ) : (a / normalizer μ q) / (1 / normalizer μ q) = a := by
          field_simp [hz.ne']
        change Tendsto (sampleMean sample (fun x => f x / q x) /
          sampleMean sample (fun x => r x / q x)) atTop (𝓝 (∫ x, f x ∂μ))
        simpa only [he] using hlim.div hrlim hrpos.ne'
  · intro μ _ hμ π _ v
    have hz : normalizer μ (fun _ => 1) = μ.real univ := by
      simp [normalizer, integral_const, smul_eq_mul]
    have hpos : ∀ᵐ x : α ∂μ, 0 < (1 : ℝ) := Filter.Eventually.of_forall fun _ => one_pos
    have hzpos : 0 < normalizer μ (fun _ => 1) := hz.symm ▸ hμ
    have hqi : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
    letI := law_probability μ (fun _ => 1) hqi hpos hzpos
    have hscale (f : α → ℝ) (hf : Integrable f μ) :
        (∫ x, f x ∂μ) = μ.real univ * (∫ x, f x ∂stationaryLaw μ (fun _ => 1)) := by
      have he := (law_weight μ (fun _ => 1) f measurable_const hpos hzpos hf).2
      simp only [div_one, hz] at he
      rw [he]
      field_simp [hμ.ne']
    constructor
    · intro h
      have hv : v = μ.real univ := by
        simpa [integral_const, smul_eq_mul, measureReal_def] using (h _ hqi).symm
      refine ⟨hv, ?_⟩
      apply Measure.ext
      intro s hs
      have hi : Integrable (s.indicator (1 : α → ℝ)) μ := hqi.indicator hs
      have heq := (h _ hi).symm.trans (hscale _ hi)
      simp only [hv, integral_indicator_one hs] at heq
      have hreal := mul_left_cancel₀ hμ.ne' heq
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        congrArg ENNReal.ofReal hreal
    · rintro ⟨rfl, rfl⟩
      exact hscale
