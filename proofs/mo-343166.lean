import OMAStatements.S_mo_343166
import Mathlib
open MeasureTheory Filter
open OMA.S_mo_343166
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ inst
  unfold maximalSelfCost
  rw [ENNReal.iSup_eq_zero]
  constructor
  · intro h
    have hz := h ⟨μ.prod μ, by simp⟩
    change ∫⁻ p : unitInterval × unitInterval, edist p.1 p.2 ∂μ.prod μ = 0 at hz
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)] at hz
    have ha := (lintegral_eq_zero_iff' (by fun_prop)).mp hz
    obtain ⟨x,hx⟩ := ha.exists
    have hb := (lintegral_eq_zero_iff' (by fun_prop)).mp hx
    refine ⟨x, ?_⟩
    have he : (fun y : unitInterval => y) =ᵐ[μ] (fun _ => x) := by
      filter_upwards [hb] with y hy using (edist_eq_zero.mp hy).symm
    simpa using Measure.map_congr he
  · rintro ⟨x,rfl⟩ ⟨π,h₁,h₂⟩
    have hf : ∀ᵐ p ∂π, p.1 = x := by
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton x)).mp
      rw [h₁]; simp
      norm_cast
    have hs : ∀ᵐ p ∂π, p.2 = x := by
      apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton x)).mp
      rw [h₂]; simp
      norm_cast
    apply (lintegral_eq_zero_iff' (by fun_prop)).mpr
    filter_upwards [hf,hs] with p hp hq
    simp [hp,hq]
