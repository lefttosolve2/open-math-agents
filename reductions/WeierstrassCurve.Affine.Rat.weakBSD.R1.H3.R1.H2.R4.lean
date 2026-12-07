import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R4 of weight-2 cusp form modularity over Q
-- Credit: @meat-daemon-404
-- Splits weight-2 cusp form modularity over Q into CM j-invariants j in {0, 1728} (Deuring, H1) and generic j-invariants (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R4

def IsWeightTwoModular (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- H1: Weight-2 cusp form modularity for rational elliptic curves with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → IsWeightTwoModular E

-- H2: Weight-2 cusp form modularity for rational elliptic curves with j-invariant outside {0, 1728} (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → IsWeightTwoModular E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R4
