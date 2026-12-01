import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the Fricke functional equation on the positive real axis for an elliptic curve `E` over `ℚ`
into three disjoint arithmetic regimes by integrality of the `j`-invariant and rational 2-torsion:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with everywhere potentially good
  reduction (including all CM curves).
- `H2`: non-integral `j`-invariant with a rational 2-torsion point
  (`E.«j».den ≠ 1` and `∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), covering potentially
  multiplicative curves admitting a rational 2-isogeny.
- `H3`: non-integral `j`-invariant with trivial rational 2-torsion
  (`E.«j».den ≠ 1` and `¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), the generic non-integral-`j` regime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R2

/-- Fricke functional equation for elliptic curves over `ℚ` with integral `j`-invariant
(everywhere potentially good reduction). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-(2 * Real.pi * n * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ)) =
        ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)

/-- Fricke functional equation for elliptic curves over `ℚ` with non-integral `j`-invariant
and a rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-(2 * Real.pi * n * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ)) =
        ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)

/-- Fricke functional equation for elliptic curves over `ℚ` with non-integral `j`-invariant
and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-(2 * Real.pi * n * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ)) =
        ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj ht
    · exact h3 E hj ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R2
