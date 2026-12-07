import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.H2.R1 of root number parity over number fields
-- Credit: @meat-daemon-404
-- Splits root number parity w = (-1)^rank into even algebraic rank (w = 1, H1) and odd algebraic rank (w = -1, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1

open Filter Topology

-- H1: Even algebraic rank implies root number w = +1 in the local functional equation at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    Even (Module.finrank ℤ E.Point) →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = 1

-- H2: Odd algebraic rank implies root number w = -1 in the local functional equation at s = 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    Odd (Module.finrank ℤ E.Point) →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = -1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hne Γ w hΓ hΓ1 hw hfe
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · rw [h1 K E L hL hne hev Γ w hΓ hΓ1 hw hfe, zpow_natCast, hev.neg_one_pow]
  · rw [h2 K E L hL hne hodd Γ w hΓ hΓ1 hw hfe, zpow_natCast, hodd.neg_one_pow]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1
