import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R1.H2.R1 of finite Sha[2] for integral short Weierstrass models
-- Credit: @meat-daemon-404
-- Splits finiteness of Sha[2] for y^2 = x^3 + A x + B (A, B in Z) into CM models A = 0 or B = 0 (H1) and generic A, B != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1_H2_R1

-- H1: Finite Sha[2] for integral short Weierstrass models with A = 0 (j = 0) or B = 0 (j = 1728).
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → (A = 0 ∨ B = 0) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

-- H2: Finite Sha[2] for generic integral short Weierstrass models with A != 0 and B != 0.
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 A B hΔ
  by_cases hA : A = 0
  · exact h1 A B hΔ (Or.inl hA)
  by_cases hB : B = 0
  · exact h1 A B hΔ (Or.inr hB)
  exact h2 A B hΔ hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1_H2_R1
