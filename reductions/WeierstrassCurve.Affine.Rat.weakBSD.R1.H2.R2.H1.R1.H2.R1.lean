import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H2.R1 split into analytic rank 0 vs analytic rank 1
-- Credit: @meat-daemon-404
-- Splits finiteness of Sha for analytic rank <= 1 into analytic rank 0 (H1) and analytic rank 1 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Analytic rank 0.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 0 →
    Finite E.tateShafarevich

-- H2: Analytic rank 1.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 E _ L hL hord
  rcases hord with h0 | h1ord
  · exact h1 E L hL h0
  · exact h2 E L hL h1ord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H2_R1
