import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the stretched-exponential Bessel K0 theta expansion over quadratic
number fields into real quadratic fields (admitting a real embedding, where all
elliptic curves are modular by Freitas-Le Hung-Siksek) and imaginary quadratic
fields (admitting no real embedding, corresponding to Bianchi modular forms). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R3

open MeasureTheory Asymptotics Filter
open scoped Topology

/-- Stretched-exponential Bessel K0 theta expansion over real quadratic number
fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    Nonempty (K →+* ℝ) →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

/-- Stretched-exponential Bessel K0 theta expansion over imaginary quadratic
number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    IsEmpty (K →+* ℝ) →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd2
  by_cases hr : Nonempty (K →+* ℝ)
  · exact h1 K E hd2 hr
  · exact h2 K E hd2 ⟨fun f ↦ hr ⟨f⟩⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R3
