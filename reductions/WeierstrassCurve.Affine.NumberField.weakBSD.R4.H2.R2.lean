import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2
-- Credit: @LiJiaHua1024

/-! Separate the Mordell–Weil parity conjecture over number fields into its even-rank
(root number +1) and odd-rank (root number -1) regimes. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R2

/-- For elliptic curves of even Mordell–Weil rank, any finite central order of the
Hasse–Weil L-function is even. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → Even m

/-- For elliptic curves of odd Mordell–Weil rank, any finite central order of the
Hasse–Weil L-function is odd. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → Odd m

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with he | ho
  · obtain ⟨k, hk⟩ := h1 K E L hL he m hm
    obtain ⟨r, hr⟩ := he
    have hr' : (Module.finrank ℤ E.Point : ℤ) = (r : ℤ) + (r : ℤ) := by exact_mod_cast hr
    omega
  · obtain ⟨k, hk⟩ := h2 K E L hL ho m hm
    obtain ⟨r, hr⟩ := ho
    have hr' : (Module.finrank ℤ E.Point : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
    omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R2
