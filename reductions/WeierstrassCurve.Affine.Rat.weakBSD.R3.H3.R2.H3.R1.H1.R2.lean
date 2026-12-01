import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the analytic-rank-zero algebraic-rank vanishing theorem for elliptic
curves `E` over `ℚ` into three disjoint arithmetic regimes by rational
`2`-torsion and integrality of the `j`-invariant `E.«j»`:
- `H1`: curves with a nontrivial rational `2`-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where rational `2`-isogeny
  descent applies directly;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant
  (`E.«j».den = 1`), having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant
  (`E.«j».den ≠ 1`), having potentially multiplicative reduction at some prime
  dividing `E.«j».den`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R2

/-- Algebraic rank vanishes at analytic order zero for elliptic curves over `ℚ`
with a nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.rank ℤ E.Point = 0

/-- Algebraic rank vanishes at analytic order zero for elliptic curves over `ℚ`
with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.rank ℤ E.Point = 0

/-- Algebraic rank vanishes at analytic order zero for elliptic curves over `ℚ`
with trivial rational `2`-torsion and non-integral `j`-invariant
(`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.rank ℤ E.Point = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 E _ L hL h0
  classical
  by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E L h2t hL h0
  · by_cases hj : E.«j».den = 1
    · exact h2 E L h2t hj hL h0
    · exact h3 E L h2t hj hL h0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R2
