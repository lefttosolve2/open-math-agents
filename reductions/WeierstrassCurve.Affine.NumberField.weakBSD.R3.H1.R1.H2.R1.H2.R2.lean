import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
# Quadratic versus higher-degree split for meromorphic continuation of L-series

Splits meromorphic continuation of the Hasse-Weil L-series over proper number-field
extensions of degree strictly greater than one into two regimes:
1. `H1`: quadratic number fields (degree equal to 2).
2. `H2`: cubic and higher-degree number fields (degree strictly greater than 2).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2

/-- Meromorphic continuation of the L-series for elliptic curves over quadratic number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation of the L-series for elliptic curves over number fields of degree at least 3. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro hquad hhigh K _ _ _ E _ hgt
  by_cases hdeg : Module.finrank ℚ K = 2
  · exact hquad K E hdeg
  · exact hhigh K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2
