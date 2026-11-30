import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H2_R1

-- standard: quadratic Artin factorization
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 → HasseWeil.HasMeromorphicContinuation E L → HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) → HasseWeil.HasMeromorphicContinuation (E.baseChange K) (L*L₁)

-- standard: Gross–Zagier and Kolyvagin over a split Heegner field
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ), d < 0 → (∀ p : ℕ, p.Prime → p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den → ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) → ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 → Finite (E.baseChange K).toAffine.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro hfactor hkol E _ d L T hd hsplit hL hT hord K _ _ hK hs
  apply hkol E d hd hsplit K hK hs (L*T) (hfactor E d L T hd hL hT K hK hs)
  rwa [meromorphicOrderAt_mul (hL.1 1) (hT.1 1)]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H2_R1
