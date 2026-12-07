import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1 of entire continuation and s = 3 summability over Q
-- Credit: @meat-daemon-404
-- Decouples the analytic continuation + convergence conjunction into entire continuation (H1, Wiles-BCDT) and L-series summability at s = 3 (H2, Hasse bound).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1

-- H1: Every elliptic curve over Q admits an entire Hasse-Weil analytic continuation (Wiles, BCDT).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ F, HasseWeil.HasAnalyticContinuation E F

-- H2: The Hasse-Weil L-series of every elliptic curve over Q converges absolutely at s = 3 (Hasse bound).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H1 := by
  intro h1 h2 E _
  exact ⟨h1 E, h2 E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1
