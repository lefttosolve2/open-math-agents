import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H1.R1 of entire Hasse-Weil analytic continuation over Q
-- Credit: @meat-daemon-404
-- Splits entire analytic continuation over Q into CM j in {0, 1728} (Deuring, H1) and generic j (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1

-- H1: Entire analytic continuation over Q for j-invariant 0 or 1728 (Deuring).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

-- H2: Entire analytic continuation over Q for generic j-invariant (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1
