import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R4 of non-existence of infinitely 2-divisible Sha[2] classes over Q
-- Credit: @meat-daemon-404
-- Splits non-existence of infinitely 2-divisible 2-torsion Sha classes over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R4

-- H1: No nonzero infinitely 2-divisible 2-torsion Sha class for j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ¬ ∃ x : E.tateShafarevich,
      x ≠ 0 ∧ 2 • x = 0 ∧ ∀ n : ℕ, ∃ y : E.tateShafarevich, 2 ^ n • y = x

-- H2: No nonzero infinitely 2-divisible 2-torsion Sha class for generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ¬ ∃ x : E.tateShafarevich,
      x ≠ 0 ∧ 2 • x = 0 ∧ ∀ n : ℕ, ∃ y : E.tateShafarevich, 2 ^ n • y = x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R4
