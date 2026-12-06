import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R3 of finite parity-matched analytic rank over number fields
-- Credit: @meat-daemon-404
-- Splits finite parity-matched order at s = 1 into even algebraic rank (even analytic order, H1) and odd algebraic rank (odd analytic order, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R3

-- H1: Even algebraic rank implies finite even meromorphic order at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧ a % 2 = 0

-- H2: Odd algebraic rank implies finite odd meromorphic order at s = 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧ a % 2 = 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · obtain ⟨a, ha, hpar⟩ := h1 K E L hL hev
    obtain ⟨k, hk⟩ := hev
    exact ⟨a, ha, by omega⟩
  · obtain ⟨a, ha, hpar⟩ := h2 K E L hL hodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨a, ha, by omega⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R3
