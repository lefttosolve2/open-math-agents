import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H1
-- Credit: @LiJiaHua1024

/-! Separate the two independent analytic inputs required by the diagonal
derivative theorem for elliptic curves `E` over `ℚ`:
H1: global analytic continuation of the Hasse-Weil L-function of `E` to an
    entire function on `ℂ` (modularity theorem for elliptic curves over `ℚ`);
H2: absolute convergence of the Hasse-Weil Dirichlet series at `s = 3`
    (elementary consequence of the Hasse bound `|a_p(E)| ≤ 2 √p`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H1_R2

/-- Global analytic continuation of the Hasse-Weil L-function for every elliptic
curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Absolute convergence of the Hasse-Weil Dirichlet series at `s = 3` for every
elliptic curve over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1.H1 := by
  intro hcont hsum E _
  exact ⟨hcont E, hsum E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H1_R2
