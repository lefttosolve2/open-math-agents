import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H2.R1 of analytic moment identity for p
-- Credit: @meat-daemon-404
-- Splits analytic moment identity for p by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: analytic moment identity for p over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

-- H2: analytic moment identity for p over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

-- H3: analytic moment identity for p over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R1
