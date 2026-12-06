import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3 of analytic rank 0 => algebraic rank 0 over Q
-- Credit: @meat-daemon-404
-- Splits Kolyvagin's rank 0 theorem into CM j-invariants j in {0, 1728} (Coates-Wiles / Rubin, H1) and generic j-invariants (Kolyvagin, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3

-- H1: Analytic rank 0 implies algebraic rank 0 for rational elliptic curves with j-invariant 0 or 1728 (Coates-Wiles, Rubin).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.finrank ℤ E.Point = 0

-- H2: Analytic rank 0 implies algebraic rank 0 for rational elliptic curves with j-invariant outside {0, 1728} (Kolyvagin).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.finrank ℤ E.Point = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2 := by
  intro h1 h2 E _ L hL hord
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hL hord
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hL hord
  exact h2 E L hj0 hj1728 hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3
