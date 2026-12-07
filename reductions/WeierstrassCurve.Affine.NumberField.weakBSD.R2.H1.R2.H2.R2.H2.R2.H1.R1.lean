import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1.R1 split into real vs imaginary quadratic fields
-- Credit: @meat-daemon-404
-- Splits quadratic theta asymptotics into real quadratic fields (H1) and imaginary quadratic fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Real quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → IsTotallyReal K →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

-- H2: Imaginary quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd2
  by_cases htr : IsTotallyReal K
  · exact h1 K E hd2 htr
  · exact h2 K E hd2 htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R1
