import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R2 of the BSD Parity Conjecture
-- Credit: @meat-daemon-404
-- Splits the BSD Parity Conjecture into even algebraic rank (root number +1, H1) and odd algebraic rank (root number -1, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R2

-- H1: Even algebraic rank implies even analytic rank at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m % 2 = 0

-- H2: Odd algebraic rank implies odd analytic rank at s = 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m % 2 = 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · rw [h1 K E L hL hev m hm]
    obtain ⟨k, hk⟩ := hev
    omega
  · rw [h2 K E L hL hodd m hm]
    obtain ⟨k, hk⟩ := hodd
    omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R2
