import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R3 of non-congruent-number analytic rank 0 torsion theorem
-- Credit: @meat-daemon-404
-- Splits the non-congruent-number rank-0 torsion statement into CM j-invariants j in {0, 1728} (Coates-Wiles / Rubin, H1) and generic j-invariants (Kolyvagin, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3

open WeierstrassCurve

-- H1: Non-congruent-number analytic rank 0 implies all points are torsion for j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    (¬ ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, IsOfFinAddOrder P

-- H2: Non-congruent-number analytic rank 0 implies all points are torsion for generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    (¬ ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, IsOfFinAddOrder P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H1 := by
  intro h1 h2 E _ L hnc hL hord
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hnc hL hord
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hnc hL hord
  exact h2 E L hj0 hj1728 hnc hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3
