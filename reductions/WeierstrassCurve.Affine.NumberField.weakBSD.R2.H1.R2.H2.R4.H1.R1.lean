import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R4.H1.R1 of modularity for minimal short Weierstrass models
-- Credit: @meat-daemon-404
-- Splits modularity for minimal integral models y^2 = x^3 + A x + B into CM models A = 0 or B = 0 (H1) and generic A, B != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Modularity for CM minimal integral models with A = 0 (j = 0) or B = 0 (j = 1728).
def H1 : Prop :=
  ∀ (A B : ℤ), (A = 0 ∨ B = 0) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      ∃ (N : ℕ) (_ : NeZero N)
        (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

-- H2: Modularity for generic minimal integral models with A != 0 and B != 0.
def H2 : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      ∃ (N : ℕ) (_ : NeZero N)
        (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4.H1 := by
  intro h1 h2 A B
  by_cases hA : A = 0
  · exact h1 A B (Or.inl hA)
  by_cases hB : B = 0
  · exact h1 A B (Or.inr hB)
  exact h2 A B hA hB

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H1_R1
