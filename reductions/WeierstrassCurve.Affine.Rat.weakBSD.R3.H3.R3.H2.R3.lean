import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier and Kolyvagin rank-one theorem over an imaginary
quadratic Heegner field `K = ℚ(√d)` (`d < 0`) into three arithmetic regimes
determined by the integrality of the `j`-invariant and rational 2-torsion:
H1: curves with integral `j`-invariant (`E.«j».den = 1`), having potentially
    good reduction at every finite prime (including all CM elliptic curves);
H2: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and a nonzero
    rational 2-torsion point, where the mod-2 Galois representation is reducible
    and 2-isogeny descent applies;
H3: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and no nonzero
    rational 2-torsion point, where potentially multiplicative reduction occurs
    without rational 2-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R3

open WeierstrassCurve WeierstrassCurve.Affine

/-- Rank-one theorem over a Heegner quadratic field for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      E.«j».den = 1 →
      Module.finrank ℤ (E⁄K).Point = 1

/-- Rank-one theorem over a Heegner quadratic field for curves with non-integral `j`-invariant
and a nonzero rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      E.«j».den ≠ 1 →
      (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      Module.finrank ℤ (E⁄K).Point = 1

/-- Rank-one theorem over a Heegner quadratic field for curves with non-integral `j`-invariant
and no nonzero rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      E.«j».den ≠ 1 →
      ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      Module.finrank ℤ (E⁄K).Point = 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H2 := by
  intro h1 h2 h3 E _ d L L₁ hd hheeg hL hord hL₁ hord₁ K _ _ _ hdeg hr
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr hj
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr hj h2t
    · exact h3 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr hj h2t

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R3
