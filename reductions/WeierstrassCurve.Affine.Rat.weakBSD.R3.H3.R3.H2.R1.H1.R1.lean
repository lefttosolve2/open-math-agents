import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier-Kolyvagin analytic-rank-at-most-1 theorem for an
elliptic curve `E` over `ℚ` into its two distinct analytic-rank regimes:
H1: analytic rank 0 (`meromorphicOrderAt L 1 = (0 : ℕ)`), where Kolyvagin's
    Euler system via an auxiliary quadratic twist forces algebraic rank 0;
H2: analytic rank 1 (`meromorphicOrderAt L 1 = (1 : ℕ)`), where the
    Gross-Zagier height formula produces a non-torsion Heegner point and
    Kolyvagin's Euler system pins the algebraic rank to 1. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1_H1_R1

open WeierstrassCurve

/-- Analytic rank 0 implies Mordell-Weil rank 0 for an elliptic curve over `ℚ`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (0 : ℕ) →
  Module.rank ℤ E.«toAffine».Point = (0 : ℕ)

/-- Analytic rank 1 implies Mordell-Weil rank 1 for an elliptic curve over `ℚ`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (1 : ℕ) →
  Module.rank ℤ E.«toAffine».Point = (1 : ℕ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H1 := by
  intro h0 h1 E _ L r hL hr hord
  by_cases hr0 : r = 0
  · subst hr0
    exact h0 E L hL hord
  · have hr1 : r = 1 := by omega
    subst hr1
    exact h1 E L hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1_H1_R1
