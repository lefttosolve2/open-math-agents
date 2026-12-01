import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R3
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier rational point of infinite order step for analytic rank 1
elliptic curves over `ℚ` into three arithmetic regimes:
H1: integral `j`-invariant (`E.«j».den = 1`), i.e., potentially good reduction everywhere;
H2: non-integral `j`-invariant (`E.«j».den ≠ 1`) with a nontrivial rational 2-torsion point,
    where 2-isogeny descent pairs with Heegner point constructions;
H3: non-integral `j`-invariant (`E.«j».den ≠ 1`) without nontrivial rational 2-torsion,
    the irreducible mod-2 Galois representation regime. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R3

open WeierstrassCurve WeierstrassCurve.Affine

/-- Analytic rank 1 yields a rational point of infinite order when `E` has integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    E.«j».den = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Analytic rank 1 yields a rational point of infinite order when `E` has non-integral
`j`-invariant and a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    E.«j».den ≠ 1 →
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Analytic rank 1 yields a rational point of infinite order when `E` has non-integral
`j`-invariant and no nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    E.«j».den ≠ 1 →
    (¬ ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H1 := by
  intro h1 h2 h3 E _ L hL hord
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E L hL hord hj
  · by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
    · exact h2 E L hL hord hj h2t
    · exact h3 E L hL hord hj h2t

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R3
