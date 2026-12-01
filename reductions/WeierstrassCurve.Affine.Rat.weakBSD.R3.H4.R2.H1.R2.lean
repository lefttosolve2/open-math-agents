import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits entire analytic continuation and interior absolute convergence at `s = 3` for the
Hasse-Weil L-function of an elliptic curve `E` over `ℚ` into three components:
- `H1`: entire analytic continuation for curves with integral `j`-invariant (`E.«j».den = 1`),
  covering all curves with potentially good reduction at every finite prime;
- `H2`: entire analytic continuation for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`),
  covering curves with potentially multiplicative reduction at some prime;
- `H3`: absolute summability of the Hasse-Weil Dirichlet series at `s = 3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R2

/-- Entire analytic continuation of the Hasse-Weil L-function for elliptic curves over `ℚ` with
integral `j`-invariant (everywhere potentially good reduction). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 → ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Entire analytic continuation of the Hasse-Weil L-function for elliptic curves over `ℚ` with
non-integral `j`-invariant (potentially multiplicative reduction at some prime). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Absolute summability of the Hasse-Weil Dirichlet series at the interior point `s = 3`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H1 := by
  intro hgood hmult hsum E _
  refine ⟨?_, hsum E⟩
  by_cases hj : E.«j».den = 1
  · exact hgood E hj
  · exact hmult E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R2
