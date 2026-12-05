import OMAStatements.S_arxiv_2004_09860
import Mathlib

namespace OMA.S_arxiv_2004_09860

open scoped NNReal

theorem hE (S : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L S) (p : ℝ) :
    capillaryEnergy S p = p * S p - ∫ z in (0 : ℝ)..p, S z := by
  have hS : AbsolutelyContinuousOnInterval S 0 p :=
    (hL.lipschitzOnWith (s := Set.uIcc 0 p)).absolutelyContinuousOnInterval
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 p :=
    (LipschitzWith.id.lipschitzOnWith (s := Set.uIcc 0 p)).absolutelyContinuousOnInterval
  have := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hid hS
  unfold capillaryEnergy
  rw [this]
  simp

theorem mainP : ∀ (S : ℝ → ℝ) (L : ℝ≥0),
    Monotone S → LipschitzWith L S → (∀ x, S x ∈ Set.Icc 0 1) →
    ∀ (oldCapillary newNonwet newWet dt : ℝ), 0 < dt →
    let newCapillary := newNonwet - newWet
    let nonwetIncrement := (S newCapillary - S oldCapillary) / dt
    let wetIncrement := ((1 - S newCapillary) - (1 - S oldCapillary)) / dt
    newNonwet * nonwetIncrement + newWet * wetIncrement = newCapillary * nonwetIncrement ∧
      (capillaryEnergy S newCapillary - capillaryEnergy S oldCapillary) / dt ≤
        newCapillary * nonwetIncrement := by
  intro S L hmono hL _ po nn nw dt hdt
  intro pn ni wi
  refine ⟨by simp only [pn, ni, wi]; ring, ?_⟩
  have hc : Continuous S := hL.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable S MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hI : (∫ z in (0 : ℝ)..pn, S z) - (∫ z in (0 : ℝ)..po, S z) = ∫ z in po..pn, S z :=
    intervalIntegral.integral_interval_sub_left (hint 0 pn) (hint 0 po)
  have key : (pn - po) * S po ≤ ∫ z in po..pn, S z := by
    rcases le_total po pn with h | h
    · have := intervalIntegral.integral_mono_on h (intervalIntegrable_const) (hint po pn)
        (fun x hx => hmono hx.1)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    · have := intervalIntegral.integral_mono_on h (hint pn po) (intervalIntegrable_const)
        (fun x hx => hmono hx.2)
      rw [intervalIntegral.integral_symm]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
  rw [hE S L hL, hE S L hL, div_le_iff₀ hdt]
  simp only [ni]
  rw [mul_div_assoc', div_mul_cancel₀ _ hdt.ne']
  linarith

end OMA.S_arxiv_2004_09860

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main :=
  OMA.S_arxiv_2004_09860.mainP
