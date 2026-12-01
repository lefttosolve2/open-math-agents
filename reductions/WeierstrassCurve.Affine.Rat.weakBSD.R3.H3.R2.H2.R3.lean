import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the existence of a negative Heegner quadratic twist `d < 0` with analytic rank `0`
(Waldspurger / Bump-Friedberg-Hoffstein / Murty-Murty) for an analytic-rank-1 elliptic curve `E`
over `ℚ` into three disjoint arithmetic regimes by `j`-invariant integrality and divisibility of
the discriminant numerator by `3`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with everywhere potentially
  good reduction.
- `H2`: non-integral `j`-invariant with `3 ∣ E.Δ.num.natAbs`, where the prime `3` enters the
  Heegner congruence modulus alongside `2`.
- `H3`: non-integral `j`-invariant with `¬ 3 ∣ E.Δ.num.natAbs`, where the discriminant numerator
  is coprime to `3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R3

/-- Existence of a negative Heegner twist with analytic rank `0` for analytic-rank-1 curves over
`ℚ` with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.«j».den = 1 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

/-- Existence of a negative Heegner twist with analytic rank `0` for analytic-rank-1 curves over
`ℚ` with non-integral `j`-invariant and `3 ∣ E.Δ.num.natAbs`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.«j».den ≠ 1 → 3 ∣ E.Δ.num.natAbs →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

/-- Existence of a negative Heegner twist with analytic rank `0` for analytic-rank-1 curves over
`ℚ` with non-integral `j`-invariant and `¬ 3 ∣ E.Δ.num.natAbs`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.«j».den ≠ 1 → ¬ 3 ∣ E.Δ.num.natAbs →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H2 := by
  intro h1 h2 h3 E _ L hcont hord
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E L hj hcont hord
  · by_cases h3d : 3 ∣ E.Δ.num.natAbs
    · exact h2 E L hj h3d hcont hord
    · exact h3 E L hj h3d hcont hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R3
