import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Split conditional negative-tail exponential-moment integrability of the
logarithmic theta profile into degree-1 number fields (where the Mellin kernel
collapses to a pure exponential) and number fields of degree at least 2. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Set
open scoped BigOperators

/-- Negative logarithmic tail exponential moments over degree-1 number fields,
conditional on central-line integrability. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let p := fun t : ℝ ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * Real.«exp» t) : ℂ)
    Integrable p → ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (fun t ↦ Real.«exp» (R * |t|) * ‖p t‖) (Iio 0)

/-- Negative logarithmic tail exponential moments over number fields of degree
at least 2, conditional on central-line integrability. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let p := fun t : ℝ ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * Real.«exp» t) : ℂ)
    Integrable p → ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (fun t ↦ Real.«exp» (R * |t|) * ‖p t‖) (Iio 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · exact h1 K E hd
  · have hd2 : 2 ≤ Module.finrank ℚ K := by omega
    exact h2 K E hd2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
