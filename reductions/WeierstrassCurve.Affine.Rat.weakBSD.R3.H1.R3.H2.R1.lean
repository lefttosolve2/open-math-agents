import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R1 of Fricke modularity identity over Q
-- Credit: @meat-daemon-404
-- Splits the weight-2 Fricke theta identity for E/Q into CM j-invariants j in {0, 1728} (Deuring, H1) and generic j-invariants (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1

open WeierstrassCurve

def HasFrickeThetaIdentity (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∀ t : ℝ, 0 < t →
    (∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-(2 * Real.pi * n * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ)) =
      ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
        ∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)

-- H1: Weight-2 Fricke theta identity for rational elliptic curves with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasFrickeThetaIdentity E

-- H2: Weight-2 Fricke theta identity for rational elliptic curves with j-invariant outside {0, 1728} (Wiles-BCDT).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasFrickeThetaIdentity E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1
