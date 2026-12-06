import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3 of analytic rank 1 => algebraic rank 1 over Q
-- Credit: @meat-daemon-404
-- Classic Gross-Zagier / Kolyvagin split: Gross-Zagier Heegner point lower bound rank >= 1 (H1) and Kolyvagin Euler system upper bound rank <= 1 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3

-- H1: Gross-Zagier lower bound: analytic rank 1 implies algebraic rank >= 1 (existence of a non-torsion Heegner point).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
      1 ≤ Module.finrank ℤ E.Point

-- H2: Kolyvagin upper bound: analytic rank 1 implies algebraic rank <= 1 (Euler system rank bound).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
      Module.finrank ℤ E.Point ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3 := by
  intro h1 h2 E _ L hL hord
  have hge := h1 E L hL hord
  have hle := h2 E L hL hord
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
