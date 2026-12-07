import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R5 of modularity for integral short Weierstrass curves
-- Credit: @meat-daemon-404
-- Splits modularity for y^2 = x^3 + A x + B (A, B in Z) into CM models A = 0 or B = 0 (H1) and generic A, B != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R5

def HasModularNewform (A B : ℤ) : Prop :=
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n →
        (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
          (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

-- H1: Modularity for CM integral short Weierstrass models A = 0 (j = 0) or B = 0 (j = 1728).
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → (A = 0 ∨ B = 0) → HasModularNewform A B

-- H2: Modularity for generic integral short Weierstrass models A != 0 and B != 0.
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 → HasModularNewform A B

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 A B hΔ
  by_cases hA : A = 0
  · exact h1 A B hΔ (Or.inl hA)
  by_cases hB : B = 0
  · exact h1 A B hΔ (Or.inr hB)
  exact h2 A B hΔ hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R5
