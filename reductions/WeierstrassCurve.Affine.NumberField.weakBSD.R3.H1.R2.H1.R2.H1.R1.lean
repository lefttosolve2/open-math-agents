import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits the completed L-function analytic continuation on `Re s > 1/2` for elliptic curves
over degree-1 number fields (`[K : ℚ] = 1`) into three classical `j`-invariant /
automorphism-group regimes:
- `H1`: `j(E) = 0` (CM by `ℤ[ζ_3]`, automorphism group of order 6).
- `H2`: `j(E) = 1728` (CM by `ℤ[i]`, automorphism group of order 4).
- `H3`: `j(E) ≠ 0` and `j(E) ≠ 1728` (generic automorphism group `{±1}`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R1

/-- Completed L-function analytic continuation for degree-1 number fields when `j(E) = 0`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    E.«j» = 0 →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} ∧
      ∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

/-- Completed L-function analytic continuation for degree-1 number fields when `j(E) = 1728`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    E.«j» = 1728 →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} ∧
      ∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

/-- Completed L-function analytic continuation for degree-1 number fields when `j(E) ≠ 0, 1728`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    E.«j» ≠ 0 →
    E.«j» ≠ 1728 →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} ∧
      ∀ s : ℂ, 3 / 2 < s.«re» →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H1 := by
  intro h0 h1728 hgen K _ _ _ E _ hdeg
  by_cases hj0 : E.«j» = 0
  · exact h0 K E hdeg hj0
  · by_cases hj1728 : E.«j» = 1728
    · exact h1728 K E hdeg hj1728
    · exact hgen K E hdeg hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R1
