import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R2 of finiteness of Sha(E)[2] over Q
-- Credit: @meat-daemon-404
-- Splits finiteness of the 2-torsion Tate-Shafarevich subgroup Sha(E)[2] into CM j-invariants j in {0, 1728} (H1) and generic j-invariants (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R2

-- H1: Finiteness of Sha(E)[2] for rational elliptic curves with j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

-- H2: Finiteness of Sha(E)[2] for rational elliptic curves with j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R2
