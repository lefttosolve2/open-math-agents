import OMAStatements.S_mo_428672
import Mathlib

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk0 hk hS0 hu hsym hpos hout hin hint
  set S := OMA.S_mo_428672.essSupp k with hSdef
  have hOS : IsOpen (Ω + S) := hΩ.add_right
  have hmemS : ∀ s, s ∈ S ↔ ∀ O : Set (Fin d → ℝ), IsOpen O → s ∈ O →
      ¬ (k =ᵐ[volume.restrict O] 0) := by
    intro s
    simp only [hSdef, OMA.S_mo_428672.essSupp, Set.mem_compl_iff, Set.mem_sUnion,
      Set.mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h O hO hs hkO
      exact h O ⟨hO, hkO⟩ hs
    · rintro h O ⟨hO, hkO⟩ hs
      exact h O hO hs hkO
  have hneg : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    rw [hmemS] at hs ⊢
    intro O hO hsO hkO
    apply hs (-O) hO.neg (by simpa using hsO)
    have hmp : MeasurePreserving (fun x => -x) (volume.restrict (-O)) (volume.restrict O) := by
      have := (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).restrict_preimage
        hO.measurableSet
      simpa [Set.neg_preimage] using this
    have := hmp.quasiMeasurePreserving.ae hkO
    filter_upwards [this] with x hx
    simpa [hsym x] using hx
  have hH : ∀ y ∈ Ω + S, (∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) ≠ 0 := by
    intro y hy
    obtain ⟨ω, hω, s, hs, rfl⟩ := hy
    have hs' := (hmemS _).1 (hneg s hs)
    intro h0
    beta_reduce at h0
    rw [lintegral_eq_zero_iff (show Measurable (fun x => ENNReal.ofReal (k (x - (ω + s)))) from
      ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.sub_const _)))] at h0
    apply hs' ((fun z => z + (ω + s)) ⁻¹' Ω) (hΩ.preimage (continuous_add_right _))
      (by simp [hω])
    have hmp : MeasurePreserving (fun z => z + (ω + s))
        (volume.restrict ((fun z => z + (ω + s)) ⁻¹' Ω)) (volume.restrict Ω) :=
      (measurePreserving_add_right volume (ω + s)).restrict_preimage hΩ.measurableSet
    have := hmp.quasiMeasurePreserving.ae h0
    filter_upwards [this] with z hz
    simp only [Pi.zero_apply, add_sub_cancel_right, ENNReal.ofReal_eq_zero] at hz
    exact le_antisymm hz (hk0 z)
  have hmeasF : Measurable (Function.uncurry fun (x y : Fin d → ℝ) =>
      ENNReal.ofReal (|u y| ^ 2 * k (x - y))) :=
    ENNReal.measurable_ofReal.comp (((hu.comp measurable_snd).abs.pow_const 2).mul
      (hk.comp (measurable_fst.sub measurable_snd)))
  rw [lintegral_lintegral_swap hmeasF.aemeasurable] at hint
  have hG : ∀ y, (∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) =
      ENNReal.ofReal (|u y| ^ 2) * ∫⁻ x in Ω, ENNReal.ofReal (k (x - y)) := by
    intro y
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul (by positivity)]
  simp_rw [hG] at hint
  have hHm : Measurable (fun y => ∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) :=
    (ENNReal.measurable_ofReal.comp (hk.comp (measurable_fst.sub measurable_snd))).lintegral_prod_left'
  rw [lintegral_eq_zero_iff (show Measurable (fun y => ENNReal.ofReal (|u y| ^ 2) *
      ∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) from
      (ENNReal.measurable_ofReal.comp (hu.abs.pow_const 2)).mul hHm)] at hint
  have hin2 : u =ᵐ[volume.restrict (Ω + S)] 0 := by
    have := (ae_restrict_iff' hOS.measurableSet).1 hint
    rw [Filter.EventuallyEq, ae_restrict_iff' hOS.measurableSet]
    filter_upwards [this] with y hy hyS
    have h1 := hy hyS
    simp only [Pi.zero_apply, mul_eq_zero, hH y hyS, or_false, ENNReal.ofReal_eq_zero] at h1
    have h2 : |u y| ^ 2 = 0 := le_antisymm h1 (by positivity)
    simpa using h2
  rw [Filter.EventuallyEq, ← Measure.restrict_add_restrict_compl (μ := volume) hOS.measurableSet]
  exact ae_add_measure_iff.2 ⟨hin2, hout⟩
