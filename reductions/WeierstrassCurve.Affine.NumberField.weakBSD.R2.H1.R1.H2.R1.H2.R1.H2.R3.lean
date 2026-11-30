import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the centered odd-jet vanishing of the regular Fourier factor by the
parity of the vanishing order `r` (the sign `(-1)^r` in the expected functional
equation of the completed L-function):

* `H1`: even vanishing order (`Even r`, corresponding to root number `+1`, where
  the Fourier transform `𝓕 p` is expected to be even after centering).
* `H2`: odd vanishing order (`Odd r`, corresponding to root number `-1`, where
  the Fourier transform `𝓕 p` is expected to be odd after centering). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R3

open MeasureTheory
open scoped FourierTransform BigOperators

/-- Centered odd-jet vanishing for even vanishing order `r` (expected root number `+1`). -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ), Even r → ∀ (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

/-- Centered odd-jet vanishing for odd vanishing order `r` (expected root number `-1`). -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ), Odd r → ∀ (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hp r F hF hF0 hfac
  rcases Nat.even_or_odd r with hr | hr
  · exact @h1 K _ _ _ E _ hp r hr F hF hF0 hfac
  · exact @h2 K _ _ _ E _ hp r hr F hF hF0 hfac

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R3
