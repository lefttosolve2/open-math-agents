import OMAStatements.S_mo_41855
import Mathlib

-- Problem: mo-41855
-- Upstream: https://mathoverflow.net/questions/41855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology


namespace OMA.Aux_mo_41855

open OMA.S_mo_41855

variable {α : Type*} [MeasurableSpace α]

theorem stationary_probability (μ : Measure α) (q : α → ℝ)
    (hq : Integrable q μ) (hqpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) : IsProbabilityMeasure (stationaryLaw μ q) := by
  constructor
  rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hq.div_const _) (hqpos.mono fun x hx =>
      div_nonneg hx.le hZ.le)]
  rw [integral_div]
  change ENNReal.ofReal (normalizer μ q / normalizer μ q) = 1
  simp [hZ.ne']

theorem weighted_integral (μ : Measure α) (q : α → ℝ) (hq : Measurable q)
    (hqpos : ∀ᵐ x ∂μ, 0 < q x) (hZ : 0 < normalizer μ q)
    (f : α → ℝ) (hf : Integrable f μ) :
    Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
      (∫ x, f x / q x ∂stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  let p : α → ℝ≥0∞ := fun x => ENNReal.ofReal (q x / normalizer μ q)
  have hp : Measurable p := (hq.div_const _).ennreal_ofReal
  have hpfin : ∀ᵐ x ∂μ, p x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (p x).toReal • (f x / q x)) =ᵐ[μ]
      (fun x => f x / normalizer μ q) := by
    filter_upwards [hqpos] with x hx
    dsimp [p]
    rw [ENNReal.toReal_ofReal (div_nonneg hx.le hZ.le)]
    field_simp [hx.ne', hZ.ne']
  change Integrable (fun x => f x / q x) (μ.withDensity p) ∧
    (∫ x, f x / q x ∂μ.withDensity p) = (∫ x, f x ∂μ) / normalizer μ q
  refine ⟨(integrable_withDensity_iff_integrable_smul' hp hpfin).2
    ((hf.div_const _).congr heq.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hp hpfin, integral_congr_ae heq,
    integral_div]

theorem uniform_law (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (π : Measure α) [IsProbabilityMeasure π] (v : ℝ) :
    (∀ f : α → ℝ, Integrable f μ → (∫ x, f x ∂μ) = v * (∫ x, f x ∂π)) ↔
      v = μ.real univ ∧ π = stationaryLaw μ (fun _ => 1) := by
  have hlaw : stationaryLaw μ (fun _ => 1) =
      ENNReal.ofReal (μ.real univ)⁻¹ • μ := by
    simp [stationaryLaw, normalizer, withDensity_const]
  constructor
  · intro h
    have hv : v = μ.real univ := by
      simpa [integral_const, measureReal_def] using
        (h (fun _ => (1 : ℝ)) (integrable_const 1)).symm
    refine ⟨hv, ?_⟩
    rw [hlaw]
    ext s hs
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π s)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hμ.le)]
    change π.real s = (μ.real univ)⁻¹ * μ.real s
    have hset : μ.real s = v * π.real s := by
      simpa only [integral_indicator_one hs] using
        h (s.indicator (1 : α → ℝ)) ((integrable_const 1).indicator hs)
    rw [hset, hv, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  · rintro ⟨rfl, rfl⟩ f _
    rw [hlaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hμ.le),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]

end OMA.Aux_mo_41855

open OMA.S_mo_41855 OMA.Aux_mo_41855 in
theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  refine ⟨?_, uniform_law⟩
  intro μ q hq hqi hqpos hZ
  refine ⟨stationary_probability μ q hqi hqpos hZ, ?_⟩
  intro f hf
  obtain ⟨hint, hval⟩ := weighted_integral μ q hq hqpos hZ f hf
  have hscaled : normalizer μ q * ((∫ x, f x ∂μ) / normalizer μ q) =
      ∫ x, f x ∂μ := by
    rw [mul_div_left_comm, div_self hZ.ne', mul_one]
  refine ⟨hint, hval, ?_, hint.const_mul _, ?_, ?_⟩
  · filter_upwards [hqpos] with x hx
    field_simp [hZ.ne', hx.ne']
  · rw [integral_const_mul, hval, hscaled]
  · intro sample hsample
    rw [hval] at hsample
    refine ⟨?_, ?_⟩
    · simpa only [hscaled] using hsample.const_mul (normalizer μ q)
    · intro r hr hrone href
      rw [(weighted_integral μ q hq hqpos hZ r hr).2, hrone] at href
      have hpos : 0 < 1 / normalizer μ q := one_div_pos.mpr hZ
      refine ⟨href.eventually_const_lt hpos, ?_⟩
      have hratio : ((∫ x, f x ∂μ) / normalizer μ q) / (1 / normalizer μ q) =
          ∫ x, f x ∂μ := by
        field_simp [hZ.ne']
      have hdiv := hsample.div href hpos.ne'
      rw [hratio] at hdiv
      exact hdiv
