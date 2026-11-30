import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the analytic-rank-1 negative Heegner quadratic-twist nonvanishing
hypothesis (Bump-Friedberg-Hoffstein / Murty-Murty) by whether the rational
elliptic curve `E` admits a nontrivial rational 2-torsion point:
H1: curves with a nontrivial rational 2-torsion point (2-isogeny descent and
    2-Selmer parity regime);
H2: curves with trivial rational 2-torsion (irreducible 2-division polynomial
    over `ℚ`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Negative Heegner quadratic-twist nonvanishing for analytic-rank-1 curves
with a nontrivial rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.«natAbs» * E.«a₁».den * E.«a₂».den * E.«a₃».den * E.«a₄».den * E.«a₆».den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

/-- Negative Heegner quadratic-twist nonvanishing for analytic-rank-1 curves
with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.«natAbs» * E.«a₁».den * E.«a₂».den * E.«a₃».den * E.«a₄».den * E.«a₆».den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H2 := by
  intro h2tor hno2tor E _ L hL hord
  by_cases h : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h2tor E L hL hord h
  · exact hno2tor E L hL hord h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R2
