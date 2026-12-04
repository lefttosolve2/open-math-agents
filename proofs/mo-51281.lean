import OMAStatements.S_mo_51281
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω inst μ hμ R hR hInt s hs
  let m := MeasurableSpace.comap R inferInstance
  let g := s.indicator (fun _ : Ω ↦ (1 : ℝ))
  let f := fun x ↦ Real.exp (-R x) / ∫ y, Real.exp (-R y) ∂μ
  have hm : m ≤ inst := measurable_iff_comap_le.mp hR
  have hr : Measurable[m] R := measurable_iff_comap_le.mpr le_rfl
  have hf : StronglyMeasurable[m] f := (hr.neg.exp.div_const _).stronglyMeasurable
  have hi : Integrable f μ := hInt.div_const _
  have hg : Integrable g μ := (integrable_const 1).indicator hs
  have hfg : f * g = s.indicator f := by
    ext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hp := condExp_mul_of_stronglyMeasurable_left (μ := μ) hf (hfg ▸ hi.indicator hs : Integrable (f * g) μ) hg
  change (μ.tilted (fun x ↦ -R x)).real s = ∫ x, μ[g | m] x ∂μ.tilted (fun x ↦ -R x)
  rw [← integral_indicator_one hs, integral_tilted, integral_tilted]
  change (∫ x, (f * g) x ∂μ) = ∫ x, (f * μ[g | m]) x ∂μ
  exact (integral_condExp hm).symm.trans (integral_congr_ae hp)
