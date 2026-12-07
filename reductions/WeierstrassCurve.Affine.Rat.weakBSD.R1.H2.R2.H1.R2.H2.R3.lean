import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R3 of nondegenerate Cassels-Tate pairing on Sha[2]
-- Credit: @meat-daemon-404
-- Splits existence of a nondegenerate Cassels-Tate pairing on Sha[2] over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R3

-- H1: Nondegenerate pairing on Sha[2] for CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

-- H2: Nondegenerate pairing on Sha[2] for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R3
