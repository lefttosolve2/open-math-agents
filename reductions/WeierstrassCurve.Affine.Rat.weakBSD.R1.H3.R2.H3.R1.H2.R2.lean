import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the meromorphic continuation and two-primary Selmer parity package by
existence of a rational two-torsion point on the elliptic curve.

The first input provides a meromorphic continuation with finite nonnegative
order at 1. The second input proves the two-primary Selmer parity congruence
for curves with a rational two-torsion point (the rational two-isogeny case).
The third input proves the same parity congruence for curves without rational
two-torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R2

/-- Existence of a meromorphic continuation with finite nonnegative order at 1. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = (d : WithTop ℤ)

/-- Two-primary Selmer parity for rational elliptic curves with a rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (L : ℂ → ℂ) (d : ℕ),
      HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = (d : WithTop ℤ) →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      d % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

/-- Two-primary Selmer parity for rational elliptic curves without a rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (L : ℂ → ℂ) (d : ℕ),
      HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = (d : WithTop ℤ) →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      d % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1.H2 := by
  intro hex htor hnotor E _
  obtain ⟨L, d, hL, hd⟩ := hex E
  refine ⟨L, d, hL, hd, ?_⟩
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact htor E ht L d hL hd
  · exact hnotor E ht L d hL hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R2
