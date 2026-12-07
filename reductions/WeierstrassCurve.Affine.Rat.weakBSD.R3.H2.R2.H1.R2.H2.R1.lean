import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits uniform 2-power descent bound for rank-0 non-congruent curves into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2.H2 := by
  intro h1 h2 E _ L
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728)
  exact h2 E L hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1
