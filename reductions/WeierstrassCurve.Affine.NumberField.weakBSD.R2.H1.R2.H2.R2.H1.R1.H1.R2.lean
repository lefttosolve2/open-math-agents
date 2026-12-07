import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1.R2 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits modularity over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: CM curves j in {0, 1728} over Q.
def H1 : Prop :=
  ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
    (A.j = 0 ∨ A.j = 1728) →
    ∃ N : ℕ, ∃ _ : NeZero N,
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

-- H2: Generic curves j outside {0, 1728} over Q.
def H2 : Prop :=
  ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
    A.j ≠ 0 → A.j ≠ 1728 →
    ∃ N : ℕ, ∃ _ : NeZero N,
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 A _
  by_cases hj0 : A.j = 0
  · exact h1 A (Or.inl hj0)
  by_cases hj1728 : A.j = 1728
  · exact h1 A (Or.inr hj1728)
  exact h2 A hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2
