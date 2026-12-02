import OMAStatements.S_mo_51281
import Mathlib

open OMA.S_mo_51281 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  classical
  intro Ω mΩ μ hμ R hR hInt s hs
  dsimp only
  let m : MeasurableSpace Ω := MeasurableSpace.comap R inferInstance
  have hm : m ≤ mΩ := hR.comap_le
  let w : Ω → ℝ := fun x => Real.exp (-R x) / ∫ x, Real.exp (-R x) ∂μ
  let g : Ω → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hw_int : Integrable w μ := hInt.div_const _
  have hw_meas : @Measurable Ω ℝ m _ w := by
    exact ((comap_measurable R).neg.exp).div_const _
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hs
  have hwg_int : Integrable (w * g) μ := by
    have heq : w * g = s.indicator w := by
      funext x
      by_cases hx : x ∈ s <;> simp [g, hx]
    rw [heq]
    exact hw_int.indicator hs
  have hpull : condExp m μ (w * g) =ᵐ[μ] w * condExp m μ g :=
    condExp_mul_of_aestronglyMeasurable_left hw_meas.aestronglyMeasurable hwg_int hg_int
  have hweighted : ∫ x, w x * condExp m μ g x ∂μ = ∫ x, w x * g x ∂μ := by
    calc
      _ = ∫ x, condExp m μ (w * g) x ∂μ := integral_congr_ae hpull.symm
      _ = _ := integral_condExp hm
  rw [integral_tilted]
  simp only [smul_eq_mul]
  change (μ.tilted (fun x => -R x) s).toReal = ∫ x, w x * condExp m μ g x ∂μ
  rw [hweighted, tilted_apply_eq_ofReal_integral' _ hs]
  have hnn : 0 ≤ ∫ x in s, w x ∂μ := by
    apply integral_nonneg
    intro x
    dsimp [w]
    positivity
  rw [ENNReal.toReal_ofReal hnn]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ s <;> simp [g, hx]


