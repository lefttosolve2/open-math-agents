import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R3.H1.R1 of Hasse-Weil meromorphic continuation over Q
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation over Q into CM j in {0, 1728} (Deuring, H1) and generic j (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H1_R1

-- H1: Hasse-Weil meromorphic continuation over Q for j-invariant 0 or 1728 (Deuring).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation over Q for generic j-invariant (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H1_R1
