import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R4 of Hasse-Weil continuation over number fields
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation over number fields into CM j-invariants j in {0, 1728} (Deuring) and generic j-invariants.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R4

open HasseWeil

-- H1: Hasse-Weil meromorphic continuation for elliptic curves over number fields with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation for elliptic curves over number fields with generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E (Or.inr hj1728)
  exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R4
