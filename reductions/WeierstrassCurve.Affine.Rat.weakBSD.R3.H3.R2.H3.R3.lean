import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R3
-- Credit: @LiJiaHua1024

/-! Split the Kolyvagin Heegner-field rank bound `Module.rank ℤ (E⁄K).Point ≤ 1` over
an imaginary quadratic field `K = ℚ(√d)` (`d < 0`) by the residue class of `d` modulo 3,
corresponding to the splitting behavior of the prime 3 in `K`:
H1: `d % 3 = 0` (the prime 3 ramifies in `K`);
H2: `d % 3 = 1` (the prime 3 splits in `K`);
H3: `d % 3 = 2` (the prime 3 is inert in `K`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R3

open WeierstrassCurve WeierstrassCurve.Affine

/-- Kolyvagin rank bound over `K = ℚ(√d)` when 3 ramifies in `K` (`d % 3 = 0`). -/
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
      d % 3 = 0 →
      Module.rank ℤ (E⁄K).Point ≤ 1

/-- Kolyvagin rank bound over `K = ℚ(√d)` when 3 splits in `K` (`d % 3 = 1`). -/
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
      d % 3 = 1 →
      Module.rank ℤ (E⁄K).Point ≤ 1

/-- Kolyvagin rank bound over `K = ℚ(√d)` when 3 is inert in `K` (`d % 3 = 2`). -/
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
      d % 3 = 2 →
      Module.rank ℤ (E⁄K).Point ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H3 := by
  intro h0 h1 h2 E _ d L L₁ hd hheeg hL hord hL₁ hord₁ K _ _ _ hdeg hr
  by_cases hm0 : d % 3 = 0
  · exact h0 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr hm0
  · by_cases hm1 : d % 3 = 1
    · exact h1 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr hm1
    · exact h2 E d L L₁ hd hheeg hL hord hL₁ hord₁ K hdeg hr (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R3
