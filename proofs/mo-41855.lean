import OMAStatements.S_mo_41855

open Filter Set MeasureTheory OMA.S_mo_41855
open scoped ENNReal Topology

namespace OMA.Importance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : α → ℝ}

private theorem prob (hi : Integrable q μ) (hp : ∀ᵐ x ∂μ, 0 < q x)
    (hz : 0 < normalizer μ q) : IsProbabilityMeasure (stationaryLaw μ q) := by
  have nn : 0 ≤ᵐ[μ] (fun x => q x / normalizer μ q) := by
    filter_upwards [hp] with x hx using (div_pos hx hz).le
  constructor
  rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) nn, integral_div]
  change ENNReal.ofReal (normalizer μ q / normalizer μ q) = 1
  rw [div_self hz.ne', ENNReal.ofReal_one]

private theorem weight (hm : Measurable q) (hp : ∀ᵐ x ∂μ, 0 < q x)
    (hz : 0 < normalizer μ q) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
    (∫ x, f x / q x ∂stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  have m : Measurable (fun x => ENNReal.ofReal (q x / normalizer μ q)) :=
    (hm.div_const _).ennreal_ofReal
  have fin : ∀ᵐ x ∂μ, ENNReal.ofReal (q x / normalizer μ q) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have changeVar : (fun x => (ENNReal.ofReal (q x / normalizer μ q)).toReal •
      (f x / q x)) =ᵐ[μ] fun x => f x / normalizer μ q := by
    filter_upwards [hp] with x hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_pos hx hz).le]
    field_simp
  unfold stationaryLaw
  rw [integrable_withDensity_iff_integrable_smul' m fin,
    integral_withDensity_eq_integral_toReal_smul m fin,
    integral_congr_ae changeVar, integral_div]
  exact ⟨(hf.div_const _).congr changeVar.symm, rfl⟩

private theorem volume [IsFiniteMeasure μ] (h : 0 < μ.real univ)
    (π : Measure α) [IsProbabilityMeasure π] (v : ℝ) :
    (∀ f : α → ℝ, Integrable f μ →
      (∫ x, f x ∂μ) = v * (∫ x, f x ∂π)) ↔
    v = μ.real univ ∧ π = stationaryLaw μ (fun _ => 1) := by
  have hn : normalizer μ (fun _ => 1) = μ.real univ := by
    simp [normalizer, integral_const]
  have hz : 0 < normalizer μ (fun _ => 1) := hn.symm ▸ h
  have hp : ∀ᵐ _ : α ∂μ, (0 : ℝ) < 1 := Eventually.of_forall fun _ => one_pos
  have := prob (integrable_const (1 : ℝ)) hp hz
  have unif (f : α → ℝ) (hf : Integrable f μ) :
      (∫ x, f x ∂μ) = μ.real univ * (∫ x, f x ∂stationaryLaw μ (fun _ => 1)) := by
    have he := (weight measurable_const hp hz hf).2
    simp only [div_one, hn] at he
    rw [he, mul_div_cancel₀ _ h.ne']
  constructor
  · intro H
    have e := H (fun _ => 1) (integrable_const _)
    simp [integral_const] at e
    refine ⟨e.symm, ?_⟩
    subst v
    apply Measure.ext
    intro s hs
    apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ := (integrable_const _).indicator hs
    have hs' := mul_left_cancel₀ h.ne' ((H _ hi).symm.trans (unif _ hi))
    simpa only [integral_indicator_one hs] using hs'
  · rintro ⟨rfl, rfl⟩
    exact unif

end OMA.Importance

open OMA.Importance

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α inst
  refine ⟨?_, fun _ _ h π _ v => volume h π v⟩
  intro μ q hm hi hp hz
  refine ⟨prob hi hp hz, ?_⟩
  intro f hf
  obtain ⟨hiw, eq⟩ := weight hm hp hz hf
  refine ⟨hiw, eq, ?_, hiw.const_mul _, ?_, ?_⟩
  · filter_upwards [hp] with x hx
    field_simp
  · rw [integral_const_mul, eq, mul_div_cancel₀ _ hz.ne']
  · intro sample H
    rw [eq] at H
    constructor
    · simpa only [mul_div_cancel₀ _ hz.ne'] using H.const_mul (normalizer μ q)
    · intro r hr hr1 R
      rw [(weight hm hp hz hr).2, hr1] at R
      have pos := div_pos one_pos hz
      refine ⟨R.eventually (lt_mem_nhds pos), ?_⟩
      simpa only [div_div_div_cancel_right₀ hz.ne', div_one] using! H.div R pos.ne'
