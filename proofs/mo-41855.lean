import OMAStatements.S_mo_41855

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

open OMA.S_mo_41855

variable {α : Type*} [MeasurableSpace α]

private theorem importance (μ : Measure α) {q f : α → ℝ}
    (hq : Measurable q) (hpos : ∀ᵐ x ∂μ, 0 < q x) (hz : 0 < normalizer μ q)
    (hf : Integrable f μ) :
    Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
    (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  let z := normalizer μ q
  change 0 < z at hz
  let d : α → ℝ≥0∞ := fun x => ENNReal.ofReal (q x / z)
  have hd : Measurable d := (hq.div_const z).ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, d x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (d x).toReal • (f x / q x)) =ᵐ[μ] fun x => f x / z := by
    filter_upwards [hpos] with x hx
    change (ENNReal.ofReal (q x / z)).toReal * (f x / q x) = f x / z
    rw [ENNReal.toReal_ofReal (div_nonneg hx.le hz.le)]
    field_simp [hx.ne', hz.ne']
  change Integrable (fun x => f x / q x) (μ.withDensity d) ∧
    (∫ x, f x / q x ∂ μ.withDensity d) = (∫ x, f x ∂μ) / z
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hd hfin, integrable_congr heq]
    exact hf.div_const z
  · rw [integral_withDensity_eq_integral_toReal_smul hd hfin,
      integral_congr_ae heq, integral_div]

private theorem stationaryLaw_prob (μ : Measure α) {q : α → ℝ}
    (hq : Integrable q μ) (hpos : ∀ᵐ x ∂μ, 0 < q x) (hz : 0 < normalizer μ q) :
    IsProbabilityMeasure (stationaryLaw μ q) := by
  constructor
  rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hq.div_const _) (hpos.mono (fun x hx =>
      div_nonneg hx.le hz.le)), integral_div]
  change ENNReal.ofReal (normalizer μ q / normalizer μ q) = 1
  rw [div_self hz.ne', ENNReal.ofReal_one]

private theorem uniformLaw (μ : Measure α) :
    stationaryLaw μ (fun _ => 1) = ENNReal.ofReal (1 / μ.real univ) • μ := by
  have h : normalizer μ (fun _ => 1) = μ.real univ := by
    simp [normalizer, integral_const]
  rw [stationaryLaw, h, withDensity_const]

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  constructor
  · intro μ q hq hqi hpos hz
    refine ⟨stationaryLaw_prob μ hqi hpos hz, ?_⟩
    intro f hf
    obtain ⟨hfi, hfe⟩ := importance μ hq hpos hz hf
    have hscale : normalizer μ q * ((∫ x, f x ∂μ) / normalizer μ q) =
        ∫ x, f x ∂μ := by
      field_simp [hz.ne']
    refine ⟨hfi, hfe, ?_, hfi.const_mul _, ?_, ?_⟩
    · filter_upwards [hpos] with x hx
      field_simp [hx.ne', hz.ne']
    · rw [integral_const_mul, hfe, hscale]
    intro sample hnum
    rw [hfe] at hnum
    constructor
    · have hlim := (tendsto_const_nhds (x := normalizer μ q)).mul hnum
      rwa [hscale] at hlim
    · intro r hr hr1 hden
      obtain ⟨_, hre⟩ := importance μ hq hpos hz hr
      rw [hre, hr1] at hden
      refine ⟨hden.eventually (Ioi_mem_nhds (one_div_pos.mpr hz)), ?_⟩
      have hlim := hnum.div hden (one_div_ne_zero hz.ne')
      have heq : ((∫ x, f x ∂μ) / normalizer μ q) / (1 / normalizer μ q) =
          ∫ x, f x ∂μ := by
        field_simp [hz.ne']
      rwa [heq] at hlim
  · intro μ _ hv π _ v
    rw [uniformLaw μ]
    constructor
    · intro h
      have hv' : v = μ.real univ := by
        simpa [integral_const] using (h (fun _ => 1) (integrable_const (1 : ℝ))).symm
      subst v
      refine ⟨rfl, ?_⟩
      ext s hs
      have hInd := h (s.indicator (fun _ => (1 : ℝ)))
        ((integrable_const (1 : ℝ)).indicator hs)
      rw [integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const]
        at hInd
      simp only [smul_eq_mul, mul_one] at hInd
      have hreal : π.real s = (1 / μ.real univ) * μ.real s := by
        calc
          π.real s = (μ.real univ * π.real s) / μ.real univ := by
            rw [mul_comm, mul_div_cancel_right₀ _ hv.ne']
          _ = (1 / μ.real univ) * μ.real s := by rw [← hInd]; ring
      rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top π s),
        ← ofReal_measureReal (measure_ne_top μ s), hreal,
        ENNReal.ofReal_mul (by positivity)]
    · rintro ⟨rfl, h⟩ f _
      rw [h, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← mul_assoc, mul_one_div_cancel hv.ne', one_mul]
