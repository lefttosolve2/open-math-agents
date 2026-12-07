import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H3.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits quadratic-extension rank bound into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H3_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) → d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 1 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 → d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 1 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1.H3 := by
  intro h1 h2 E _ d L L₁ hd
  by_cases hj0 : E.j = 0
  · exact h1 E d L L₁ (Or.inl hj0) hd
  by_cases hj1728 : E.j = 1728
  · exact h1 E d L L₁ (Or.inr hj1728) hd
  exact h2 E d L L₁ hj0 hj1728 hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H3_R1
