import OMAStatements.S_mo_273394
import Mathlib

-- Proof against the statement in pull request 128824.

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_273394.W

theorem sol :
    ∀ (φ : ℝ → ℝ), (∀ x > 0, φ (-x) < φ x) →
      ∀ β > 0, Integrable (fun x : ℝ => x * φ (β * x)) (gaussianReal 0 1) →
        0 < ∫ x, x * φ (β * x) ∂gaussianReal 0 1 := by
  intro φ hφ β hβ hF
  set γ := gaussianReal 0 1 with hγ
  set F : ℝ → ℝ := fun x => x * φ (β * x) with hFdef
  have hmap : γ.map (fun x => -x) = γ := by
    rw [hγ, gaussianReal_map_neg, neg_zero]
  have hFm : Integrable F (γ.map (fun x => -x)) := by rw [hmap]; exact hF
  have hFneg : Integrable (fun x => F (-x)) γ :=
    (integrable_map_measure hFm.aestronglyMeasurable measurable_neg.aemeasurable).mp hFm
  have hsym : ∫ x, F (-x) ∂γ = ∫ x, F x ∂γ := by
    rw [← integral_map measurable_neg.aemeasurable hFm.aestronglyMeasurable, hmap]
  set G : ℝ → ℝ := fun x => F x + F (-x) with hGdef
  have hG : Integrable G γ := hF.add hFneg
  have hGint : ∫ x, G x ∂γ = 2 * ∫ x, F x ∂γ := by
    rw [hGdef, integral_add hF hFneg, hsym]; ring
  have hGnn : 0 ≤ G := by
    intro x
    simp only [hGdef, hFdef, Pi.zero_apply]
    rcases lt_trichotomy x 0 with h | h | h
    · have := hφ (-(β * x)) (by nlinarith)
      rw [neg_neg] at this
      have e : β * -x = -(β * x) := by ring
      rw [e]
      nlinarith
    · subst h; simp
    · have := hφ (β * x) (by positivity)
      have e : β * -x = -(β * x) := by ring
      rw [e]
      nlinarith
  have hsupp : ({0}ᶜ : Set ℝ) ⊆ Function.support G := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Function.mem_support, hGdef, hFdef]
    rcases lt_or_gt_of_ne hx with h | h
    · have := hφ (-(β * x)) (by nlinarith)
      rw [neg_neg] at this
      have e : β * -x = -(β * x) := by ring
      rw [e]
      nlinarith
    · have := hφ (β * x) (by positivity)
      have e : β * -x = -(β * x) := by ring
      rw [e]
      nlinarith
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hpos : 0 < γ (Function.support G) := by
    have h1 : γ ({0}ᶜ) = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton,
        measure_univ, tsub_zero]
    have := measure_mono (μ := γ) hsupp
    rw [h1] at this
    exact lt_of_lt_of_le one_pos this
  have := (integral_pos_iff_support_of_nonneg hGnn hG).mpr hpos
  rw [hGint] at this
  linarith

end OMA.S_mo_273394.W

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := OMA.S_mo_273394.W.sol
