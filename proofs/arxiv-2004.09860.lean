import OMAStatements.S_arxiv_2004_09860
import Mathlib

open OMA.S_arxiv_2004_09860
open scoped NNReal

theorem OMA.core (S : ℝ → ℝ) (L : ℝ≥0) (hmono : Monotone S) (hLip : LipschitzWith L S)
    (a b : ℝ) : capillaryEnergy S b - capillaryEnergy S a ≤ b * (S b - S a) := by
  have hac : ∀ u v, AbsolutelyContinuousOnInterval S u v := fun u v =>
    (hLip.lipschitzOnWith).absolutelyContinuousOnInterval
  have hi : ∀ u v, IntervalIntegrable (deriv S) MeasureTheory.volume u v := fun u v =>
    (hac u v).intervalIntegrable_deriv
  have hi2 : ∀ u v, IntervalIntegrable (fun z => z * deriv S z) MeasureTheory.volume u v :=
    fun u v => (hi u v).continuousOn_mul continuousOn_id
  have hE : capillaryEnergy S b - capillaryEnergy S a = ∫ z in a..b, z * deriv S z :=
    intervalIntegral.integral_interval_sub_left (hi2 0 b) (hi2 0 a)
  have hF : b * (S b - S a) = ∫ z in a..b, b * deriv S z := by
    rw [intervalIntegral.integral_const_mul, (hac a b).integral_deriv_eq_sub]
  have hd : ∀ z, 0 ≤ deriv S z := fun z => hmono.deriv_nonneg
  have key : 0 ≤ ∫ z in a..b, (b * deriv S z - z * deriv S z) := by
    rcases le_total a b with hab | hab
    · apply intervalIntegral.integral_nonneg hab
      intro u hu
      have h1 := mul_nonneg (sub_nonneg.mpr hu.2) (hd u)
      show 0 ≤ b * deriv S u - u * deriv S u
      linarith
    · rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hab
      intro u hu
      have h1 := mul_nonneg (sub_nonneg.mpr hu.1) (hd u)
      show 0 ≤ -(b * deriv S u - u * deriv S u)
      linarith
  rw [intervalIntegral.integral_sub ((hi a b).const_mul b) (hi2 a b)] at key
  rw [hE, hF]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hmono hLip hS old nw ww dt hdt
  have hcore := OMA.core S L hmono hLip old (nw - ww)
  show nw * ((S (nw - ww) - S old) / dt) + ww * (((1 - S (nw - ww)) - (1 - S old)) / dt)
      = (nw - ww) * ((S (nw - ww) - S old) / dt) ∧
    (capillaryEnergy S (nw - ww) - capillaryEnergy S old) / dt
      ≤ (nw - ww) * ((S (nw - ww) - S old) / dt)
  refine ⟨by ring, ?_⟩
  rw [div_le_iff₀ hdt]
  have h2 : (nw - ww) * ((S (nw - ww) - S old) / dt) * dt
      = (nw - ww) * (S (nw - ww) - S old) := by
    field_simp
  rw [h2]
  exact hcore
