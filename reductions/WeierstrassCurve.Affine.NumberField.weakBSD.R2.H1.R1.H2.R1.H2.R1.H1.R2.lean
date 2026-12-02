import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the entire Fourier extension of the unit-scale logarithmic profile by
number field degree into degree-one fields (where the kernel collapses to the
classical exponential) and number fields of degree at least two (where the
kernel is a multi-dimensional Bessel integral). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R2

open MeasureTheory
open scoped FourierTransform

/-- Entire extension of the normalized Fourier transform over degree-one number
fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let U := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    let p := fun t : ℝ ↦ (Real.«exp» t : ℂ) * U (Real.«exp» t)
    Integrable p → ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ y : ℝ, H y = 𝓕 p y

/-- Entire extension of the normalized Fourier transform over number fields of
degree at least two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let U := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    let p := fun t : ℝ ↦ (Real.«exp» t : ℂ) * U (Real.«exp» t)
    Integrable p → ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ y : ℝ, H y = 𝓕 p y

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · exact h1 K E hd
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R2
