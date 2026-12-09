import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits modular transformation identity over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ L₁ L₂ : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₁ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₂ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * (((A : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        ∀ s : ℂ, L₁ s = -(((C : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) * L₂ (2 - s)

/- ## Mellin uniqueness across a vertical strip -/

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ L₁ L₂ : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₁ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₂ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * (((A : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        ∀ s : ℂ, L₁ s = -(((C : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) * L₂ (2 - s)

/- ## Mellin uniqueness across a vertical strip -/

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1
