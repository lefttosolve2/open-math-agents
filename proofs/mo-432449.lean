import OMAStatements.S_mo_432449
import Mathlib

/-! Disintegration: take the regular conditional distribution of the identity given `π`. -/

open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _ μ
  have : Nonempty Z := nonempty_of_isProbabilityMeasure γ
  set ν : Kernel X Z := condDistrib (fun z => z) π γ with hν
  have hjoint : μ ⊗ₘ ν = γ.map (fun z => (π z, z)) :=
    compProd_map_condDistrib (μ := γ) (X := π) (Y := fun z => z) aemeasurable_id
  have hgm : Measurable (fun z : Z => (π z, z)) := hπ.prodMk measurable_id
  have hS : MeasurableSet {w : X × Z | π w.2 = w.1} :=
    measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  have hae : ∀ᵐ x ∂μ, ∀ᵐ z ∂(ν x), π z = x := by
    have h1 : ∀ᵐ w ∂(μ ⊗ₘ ν), π w.2 = w.1 := by
      rw [hjoint, ae_map_iff hgm.aemeasurable hS]
      exact Filter.Eventually.of_forall (fun z => rfl)
    exact Measure.ae_ae_of_ae_compProd h1
  have hae2 : ∀ᵐ x ∂μ, (ν x) (π ⁻¹' {x})ᶜ = 0 := by
    filter_upwards [hae] with x hx
    rw [ae_iff] at hx
    exact hx
  refine ⟨ν, inferInstance, hae2, ?_, ?_⟩
  · intro C hC
    exact ((ν.measurable_coe hC).ennreal_toReal).comp hπ
  · intro f hf
    have hrestr : ∀ᵐ x ∂μ, (∫ y in π ⁻¹' {x}, f y ∂(ν x)) = ∫ y, f y ∂(ν x) := by
      filter_upwards [hae] with x hx
      rw [Measure.restrict_eq_self_of_ae_mem (by simpa using hx)]
    rw [integral_congr_ae hrestr]
    have hsnd : (γ.map (fun z => (π z, z))).map Prod.snd = γ := by
      rw [Measure.map_map measurable_snd hgm]
      exact Measure.map_id
    have hfm : AEStronglyMeasurable (fun w : X × Z => f w.2) (γ.map (fun z => (π z, z))) := by
      have : AEStronglyMeasurable f ((γ.map (fun z => (π z, z))).map Prod.snd) := by
        rw [hsnd]; exact hf.1
      exact this.comp_aemeasurable measurable_snd.aemeasurable
    have hint : Integrable (fun w : X × Z => f w.2) (μ ⊗ₘ ν) := by
      rw [hjoint]
      exact (integrable_map_measure hfm hgm.aemeasurable).2 hf
    have h2 := Measure.integral_compProd hint
    simp only at h2
    rw [← h2, hjoint, integral_map hgm.aemeasurable hfm]
