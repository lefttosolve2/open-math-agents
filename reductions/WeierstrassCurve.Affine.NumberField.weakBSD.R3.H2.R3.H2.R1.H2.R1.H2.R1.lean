import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Reduce quadratic descent of meromorphic continuation over CM fields to
unconditional meromorphic continuation over CM fields by dropping the auxiliary
quadratic extension, and split into imaginary quadratic CM fields (degree 2)
and higher-degree CM fields. -/

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H2_R1

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1

/-- Unconditional meromorphic continuation of the Hasse-Weil L-function for
elliptic curves over imaginary quadratic CM fields (degree 2 over Q). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    IsCMField K → Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Unconditional meromorphic continuation of the Hasse-Weil L-function for
elliptic curves over higher-degree CM fields (degree other than 2 over Q). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    IsCMField K → Module.finrank ℚ K ≠ 2 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ E _ hCM _ _
  by_cases hd : Module.finrank ℚ K = 2
  · exact h1 K E hCM hd
  · exact h2 K E hCM hd

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H2_R1
