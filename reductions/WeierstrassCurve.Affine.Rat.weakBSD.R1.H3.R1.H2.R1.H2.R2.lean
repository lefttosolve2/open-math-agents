import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Additive twists of elliptic curve L-functions

Separate weight-two modularity from the functional equation for cusp forms.
-/

-- Credit: @SwetoFill

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2

open scoped ModularForm CongruenceSubgroup

/-- Weight-two modularity in the form needed to transfer additive twists. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
      ∀ n : ℕ, 0 < n → (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 f) =
        (E.LFunction n : ℂ)

/-- The completed additive twists of a weight-two cusp form satisfy reciprocity. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ L₁ L₂ : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₁ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 f) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        (∀ s : ℂ, 3 / 2 < s.re →
          L₂ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 f) *
              Complex.exp (2 * Real.pi * Complex.I * n * (((A : ℝ) / (C : ℝ) : ℝ) : ℂ))) s) →
        ∀ s : ℂ, L₁ s = -(((C : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) * L₂ (2 - s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H2 := by
  intro modularity cuspFormEquation E elliptic
  obtain ⟨N, hN, f, hcoeff⟩ := modularity E
  refine ⟨N, hN, ?_⟩
  intro A B C D hdet hdiv hC L₁ L₂ hL₁ hL₂ hseries₁ hseries₂
  have twist_eq (phase : ℕ → ℂ) (s : ℂ) :
      LSeries (fun n ↦ (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 f) * phase n) s =
      LSeries (fun n ↦ (E.LFunction n : ℂ) * phase n) s := by
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term_def]
    · simp only [LSeries.term_def, if_neg hn, hcoeff n (Nat.pos_of_ne_zero hn)]
  apply cuspFormEquation N hN f A B C D hdet hdiv hC L₁ L₂ hL₁ hL₂
  · intro s hs
    rw [twist_eq, hseries₁ s hs]
  · intro s hs
    rw [twist_eq, hseries₂ s hs]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2
