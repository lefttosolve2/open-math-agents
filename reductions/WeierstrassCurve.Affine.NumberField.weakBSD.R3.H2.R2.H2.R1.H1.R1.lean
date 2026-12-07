import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H1.R1 of Mordell-Weil over number fields
-- Credit: @meat-daemon-404
-- Splits the Mordell-Weil Theorem over number fields into CM j-invariants j in {0, 1728} (H1) and generic j-invariants (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H1_R1

-- H1: Mordell-Weil finite generation over number fields for elliptic curves with j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → Module.Finite ℤ E.Point

-- H2: Mordell-Weil finite generation over number fields for elliptic curves with j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → Module.Finite ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E (Or.inr hj1728)
  exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H1_R1
