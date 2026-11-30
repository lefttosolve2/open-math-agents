import OMAStatements.S_mo_51281
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω inst μ _ R hR hint s hs
  intro ν
  set m : MeasurableSpace Ω := MeasurableSpace.comap R inferInstance with hm
  have hm0 : m ≤ inst := hR.comap_le
  set Z : ℝ := ∫ x, Real.exp (-R x) ∂μ with hZ
  set h : Ω → ℝ := fun x => Real.exp (-R x) / Z with hh
  have hRm : Measurable[m] R := comap_measurable R
  have hhm : StronglyMeasurable[m] h :=
    ((Real.continuous_exp.measurable.comp hRm.neg).div_const Z).stronglyMeasurable
  have h1 : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hhint : Integrable h μ := hint.div_const Z
  have hhg : Integrable (h * s.indicator (fun _ : Ω => (1 : ℝ))) μ := by
    have : h * s.indicator (fun _ : Ω => (1 : ℝ)) = s.indicator h := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [this]; exact hhint.indicator hs
  have hrhs : ∫ x, (condExp m μ (s.indicator (fun _ ↦ (1 : ℝ)))) x ∂ν =
      ∫ x, (h * s.indicator (fun _ : Ω => (1 : ℝ))) x ∂μ := by
    rw [integral_tilted]
    simp only [smul_eq_mul]
    calc ∫ x, Real.exp (-R x) / Z * (condExp m μ (s.indicator (fun _ ↦ (1 : ℝ)))) x ∂μ
        = ∫ x, (h * condExp m μ (s.indicator (fun _ ↦ (1 : ℝ)))) x ∂μ := rfl
      _ = ∫ x, (condExp m μ (h * s.indicator (fun _ ↦ (1 : ℝ)))) x ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_left hhm hhg h1] with x hx
          exact hx.symm
      _ = _ := integral_condExp hm0
  rw [hrhs]
  have hlhs : (ν s).toReal = ∫ x, s.indicator (fun _ : Ω => (1 : ℝ)) x ∂ν := by
    rw [integral_indicator_const _ hs]
    simp [Measure.real]
  rw [hlhs, integral_tilted]
  simp only [smul_eq_mul]
  rfl
