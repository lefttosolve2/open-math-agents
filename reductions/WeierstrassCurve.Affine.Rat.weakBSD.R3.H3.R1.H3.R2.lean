import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3.R2 of rank-1 descent quotient sandwich over Q
-- Credit: @meat-daemon-404
-- Splits the analytic rank 1 descent quotient sandwich m * |E[m]| <= |E(Q)/mE(Q)| < m^2 * |E[m]| into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R2

def HasRankOneDescentSandwich (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧
    m * Nat.card {P : E.Point // m • P = 0} ≤
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) ∧
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
      m ^ 2 * Nat.card {P : E.Point // m • P = 0}

-- H1: Analytic rank 1 descent quotient sandwich for CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    HasRankOneDescentSandwich E

-- H2: Analytic rank 1 descent quotient sandwich for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    HasRankOneDescentSandwich E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H3 := by
  intro h1 h2 E _ L hL h0 h1d
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hL h0 h1d
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hL h0 h1d
  exact h2 E L hj0 hj1728 hL h0 h1d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R2
