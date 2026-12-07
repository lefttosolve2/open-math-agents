import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2.R2 of Gross-Zagier non-torsion point over Q
-- Credit: @meat-daemon-404
-- Splits existence of a non-torsion rational point when ord_{s=1} L(E, s) = 1 into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R2

-- H1: Analytic rank 1 implies a non-torsion rational point for j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

-- H2: Analytic rank 1 implies a non-torsion rational point for generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 E _ L hL hord
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hL hord
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hL hord
  exact h2 E L hj0 hj1728 hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R2
