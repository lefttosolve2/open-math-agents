import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H1 (Hasse-Weil analytic continuation over ℚ).
-- Credit: @LiJiaHua1024

/-!
Splits Hasse-Weil analytic continuation over `ℚ` (`HasseWeil.HasAnalyticContinuation E L`) into three
disjoint arithmetic classes according to rational `2`-torsion and integrality of `E.«j»`:
- `H1`: curves possessing a nonzero rational `2`-torsion point (`∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0`),
  whose mod-`2` Galois representation is reducible.
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having potentially good reduction at every prime.
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R2

/-- Hasse-Weil analytic continuation for elliptic curves over `ℚ` with a rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Hasse-Weil analytic continuation for elliptic curves over `ℚ` with trivial rational `2`-torsion
and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) → E.«j».den = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Hasse-Weil analytic continuation for elliptic curves over `ℚ` with trivial rational `2`-torsion
and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) → E.«j».den ≠ 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H1 := by
  classical
  intro h1 h2 h3 E _
  by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
  · exact h1 E htor
  · by_cases hj : E.«j».den = 1
    · exact h2 E htor hj
    · exact h3 E htor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R2
