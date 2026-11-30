import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H1
-- Credit: @LiJiaHua1024

/-! Split the Heegner quadratic-twist non-vanishing step (existence of `d < 0`
satisfying the local Heegner splitting conditions with `meromorphicOrderAt L₁ 1 = 0`
for an elliptic curve `E` over `ℚ` of analytic rank 1) by the existence of a
nontrivial `ℚ`-rational 2-torsion point on `E`:
H1: elliptic curves over `ℚ` with a nontrivial `ℚ`-rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where rational 2-isogeny descent
    and 2-Selmer parity constrain the quadratic twist family;
H2: elliptic curves over `ℚ` with trivial `ℚ`-rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where the 2-division cubic is
    irreducible over `ℚ` and Waldspurger / Bump-Friedberg-Hoffstein non-vanishing
    applies without rational 2-isogenies. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Heegner quadratic-twist non-vanishing for rank-1 curves over `ℚ` with nontrivial 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.«num».«natAbs» * E.«a₁».«den» * E.«a₂».«den» * E.«a₃».«den» *
            E.«a₄».«den» * E.«a₆».«den» →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

/-- Heegner quadratic-twist non-vanishing for rank-1 curves over `ℚ` with trivial 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.«num».«natAbs» * E.«a₁».«den» * E.«a₂».«den» * E.«a₃».«den» *
            E.«a₄».«den» * E.«a₆».«den» →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.«b₂» / 4, 0, d ^ 2 * E.«b₄» / 2, d ^ 3 * E.«b₆» / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H1 := by
  intro h1 h2 E _ L hL hord
  classical
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 E L h2t hL hord
  · refine h2 E L (fun Q hQ => ?_) hL hord
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R1
