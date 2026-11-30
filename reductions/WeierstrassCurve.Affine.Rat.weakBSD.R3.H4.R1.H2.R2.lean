import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the quadratic height-box upper rank bound at analytic order `r ≥ 2`
by the parity of the analytic order `r`:
H1: even analytic order `r ≥ 2` (`Even r`, root number `+1` regime);
H2: odd analytic order `r ≥ 3` (`Odd r`, root number `-1` regime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R2

/-- Quadratic height-box upper bound for rational elliptic curves of even analytic order `r ≥ 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r → Even r →
    ∀ C : ℝ, 0 < C → ∃ B : ℕ, 0 < B ∧ ∀ S : Finset E.Point,
      (∀ P ∈ S, Height.logHeight P.xRep ≤ C * (B : ℝ) ^ 2) → S.card < B ^ (r + 1)

/-- Quadratic height-box upper bound for rational elliptic curves of odd analytic order `r ≥ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r → Odd r →
    ∀ C : ℝ, 0 < C → ∃ B : ℕ, 0 < B ∧ ∀ S : Finset E.Point,
      (∀ P ∈ S, Height.logHeight P.xRep ≤ C * (B : ℝ) ^ 2) → S.card < B ^ (r + 1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H2 := by
  intro h1 h2 E hE L r hL hr hord C hC
  rcases Nat.even_or_odd r with hev | hodd
  · exact h1 E L r hL hr hord hev C hC
  · exact h2 E L r hL hr hord hodd C hC

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R2
