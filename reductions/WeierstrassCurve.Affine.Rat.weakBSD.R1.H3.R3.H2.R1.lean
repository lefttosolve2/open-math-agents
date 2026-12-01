import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H2
-- Credit: @LiJiaHua1024
--
-- Splits Hasse-Weil Dirichlet convergence and analytic continuation into three components:
-- H1: Absolute convergence of the Hasse-Weil Dirichlet series on Re(s) > 3/2 (Hasse bound).
-- H2: Analytic continuation for elliptic curves with integral j-invariant (everywhere potentially
--     good reduction).
-- H3: Analytic continuation for elliptic curves with non-integral j-invariant (potential
--     multiplicative reduction at some prime).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.«re» → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 → ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3.H2 := by
  intro h1 h2 h3 E _
  refine ⟨h1 E, ?_⟩
  classical
  by_cases hj : E.«j».den = 1
  · exact h2 E hj
  · exact h3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1
