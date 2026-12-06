import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1.R3 of local functional equation parity over number fields
-- Credit: @meat-daemon-404
-- Splits the local functional equation L(2 - z) = u(z) L(z) with u(1) = (-1)^rank into even algebraic rank (u(1) = +1, H1) and odd algebraic rank (u(1) = -1, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R3

open Filter Topology

-- H1: Even algebraic rank implies a local functional equation near s = 1 with root number u(1) = +1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

-- H2: Odd algebraic rank implies a local functional equation near s = 1 with root number u(1) = -1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = -1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · obtain ⟨u, hc, hu1, hfe⟩ := h1 K E L hL hev
    exact ⟨u, hc, by rw [hu1, hev.neg_one_pow], hfe⟩
  · obtain ⟨u, hc, hu1, hfe⟩ := h2 K E L hL hodd
    exact ⟨u, hc, by rw [hu1, hodd.neg_one_pow], hfe⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R3
