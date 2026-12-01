import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic continuation of the Hasse–Weil L-series for an elliptic curve `E` over `ℚ`
into three disjoint arithmetic regimes determined by rational `2`-torsion and integrality of
`E.«j»`:
- `H1`: curves with a nontrivial rational `2`-torsion point (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`);
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R2

/-- Analytic continuation of the Hasse–Weil L-series for elliptic curves over `ℚ` possessing a
nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Analytic continuation of the Hasse–Weil L-series for elliptic curves over `ℚ` with trivial
rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Analytic continuation of the Hasse–Weil L-series for elliptic curves over `ℚ` with trivial
rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main :
    H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H1 := by
  intro h1 h2 h3 E _
  classical
  by_cases htors : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E htors
  · by_cases hj : E.«j».den = 1
    · exact h2 E htors hj
    · exact h3 E htors hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R2
