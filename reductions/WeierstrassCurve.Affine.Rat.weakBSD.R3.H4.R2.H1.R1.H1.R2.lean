import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits entire analytic continuation of the Hasse-Weil L-function of an elliptic curve `E`
over `ℚ` into three disjoint arithmetic regimes by `j`-invariant integrality and rational 2-torsion:
- `H1`: curves with integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and a nontrivial rational 2-torsion point.
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and no nontrivial rational 2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R2

/-- Entire analytic continuation for elliptic curves over `ℚ` with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Entire analytic continuation for elliptic curves over `ℚ` with non-integral `j`-invariant
and a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Entire analytic continuation for elliptic curves over `ℚ` with non-integral `j`-invariant
and no nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ¬(∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ F, HasseWeil.HasAnalyticContinuation E F

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1.H1 := by
  intro hgood hmult2 hmultno2 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact hgood E hj
  · by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact hmult2 E hj h2
    · exact hmultno2 E hj h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R2
