import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the `2`-primary image of `E.tateShafarevich` under restriction to the
`2`-division field `K` (away from analytic orders `0` and `1`) into three disjoint arithmetic
classes according to rational `2`-torsion and integrality of `E.«j»`:
- `H1`: curves with a nontrivial rational `2`-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where the `2`-division field has degree at most `2`;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at primes dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-- Finiteness of the restricted `2`-primary image for curves with a nontrivial rational
`2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    let r := ContinuousCohomology.«map» φ (CategoryTheory.CategoryStruct.«id»
      (TopRep.res φ.«toMonoidHom» E.galoisRepresentation)) 1
    ((fun x : E.tateShafarevich => r.hom x.val) ''
      {x : E.tateShafarevich | ∃ k : ℕ, 2^k • x = 0}).Finite

/-- Finiteness of the restricted `2`-primary image for curves with trivial rational `2`-torsion
and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    let r := ContinuousCohomology.«map» φ (CategoryTheory.CategoryStruct.«id»
      (TopRep.res φ.«toMonoidHom» E.galoisRepresentation)) 1
    ((fun x : E.tateShafarevich => r.hom x.val) ''
      {x : E.tateShafarevich | ∃ k : ℕ, 2^k • x = 0}).Finite

/-- Finiteness of the restricted `2`-primary image for curves with trivial rational `2`-torsion
and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    let r := ContinuousCohomology.«map» φ (CategoryTheory.CategoryStruct.«id»
      (TopRep.res φ.«toMonoidHom» E.galoisRepresentation)) 1
    ((fun x : E.tateShafarevich => r.hom x.val) ''
      {x : E.tateShafarevich | ∃ k : ℕ, 2^k • x = 0}).Finite

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro htor hgood hmult E _ L hL h0 h1
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact htor E L hL h0 h1 h2
  · by_cases hj : E.«j».den = 1
    · exact hgood E L hL h0 h1 h2 hj
    · exact hmult E L hL h0 h1 h2 hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
