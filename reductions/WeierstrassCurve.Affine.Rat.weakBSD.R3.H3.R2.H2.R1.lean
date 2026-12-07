import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H2.R1 of non-vanishing quadratic twist existence
-- Credit: @meat-daemon-404
-- Splits Bump-Friedberg-Hoffstein / Murty-Murty non-vanishing quadratic twist existence into CM j-invariants j in {0, 1728} (H1) and generic j-invariants (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R1

def HasNonVanishingHeegnerTwist (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ d : ℤ, d < 0 ∧
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
    meromorphicOrderAt L₁ 1 = 0

-- H1: Non-vanishing Heegner quadratic twist existence for rational elliptic curves with j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasNonVanishingHeegnerTwist E

-- H2: Non-vanishing Heegner quadratic twist existence for rational elliptic curves with j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasNonVanishingHeegnerTwist E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H2 := by
  intro h1 h2 E _ L hL hord
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hL hord
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hL hord
  exact h2 E L hj0 hj1728 hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R1
