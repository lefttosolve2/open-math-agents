import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier-Kolyvagin finiteness of the Tate-Shafarevich group
`E.tateShafarevich` for analytic rank at most 1 into three arithmetic regimes
by analytic rank (`meromorphicOrderAt L 1 = 0` vs. `1`) and integrality of the
`j`-invariant (`E.«j».den = 1`):
H1: analytic rank 0 (`meromorphicOrderAt L 1 = 0`, where Kolyvagin's Euler
    system gives finiteness of `Sha(E)` directly);
H2: analytic rank 1 (`meromorphicOrderAt L 1 = 1`) with integral `j`-invariant
    (`E.«j».den = 1`, i.e., potentially good reduction everywhere);
H3: analytic rank 1 (`meromorphicOrderAt L 1 = 1`) with non-integral
    `j`-invariant (`E.«j».den ≠ 1`, i.e., multiplicative reduction at some
    prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H2_R2

/-- Finiteness of `Sha(E)` when the Hasse-Weil L-function has analytic rank 0. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 0 →
    Finite E.tateShafarevich

/-- Finiteness of `Sha(E)` for analytic rank 1 curves with integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    E.«j».den = 1 →
    Finite E.tateShafarevich

/-- Finiteness of `Sha(E)` for analytic rank 1 curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    E.«j».den ≠ 1 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 E _ L hL hord
  classical
  rcases hord with h0 | h1ord
  · exact h1 E L hL h0
  · by_cases hj : E.«j».den = 1
    · exact h2 E L hL h1ord hj
    · exact h3 E L hL h1ord hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H2_R2
