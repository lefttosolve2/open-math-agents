import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the meromorphic continuation of the Hasse-Weil L-function over Q
according to whether the j-invariant is integral (potentially good reduction
everywhere, including all rational CM curves) or non-integral (potentially
multiplicative reduction at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R2

/-- Meromorphic continuation for rational elliptic curves with integral j-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Meromorphic continuation for rational elliptic curves with non-integral j-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3.H1 := by
  intro hgood hmult E _
  by_cases hj : E.«j».den = 1
  · exact hgood E hj
  · exact hmult E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R2
