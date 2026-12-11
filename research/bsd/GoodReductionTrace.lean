-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The good-reduction trace by quadratic characters

For an elliptic Weierstrass model in odd characteristic, completing the
square identifies each fiber of the affine equation with a square-root
fiber. Summing their cardinalities evaluates the point-count trace in
`WeierstrassCurve.localPolynomial`.

For 234446.a1 the quadratic-character argument is
`4 * x^3 - 3 * x^2 - 316 * x + 1156`. The companion script
`fourier_coefficients_234446.py` uses the resulting point count at good
primes.
-/

open scoped BigOperators

namespace LeftToSolve.BSD

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The discriminant of the affine equation as a quadratic in its second coordinate. -/
def fiberDiscriminant (W : WeierstrassCurve.Affine F) (x : F) : F :=
  (W.a₁ * x + W.a₃) ^ 2 + 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

private def fiberEquiv (W : WeierstrassCurve.Affine F) (x : F) (hF : ringChar F ≠ 2) :
    {y : F // W.Equation x y} ≃ {z : F // z ^ 2 = fiberDiscriminant W x} := by
  have twoNe : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let b := W.a₁ * x + W.a₃
  refine
    { toFun := fun ⟨y, hy⟩ ↦ ⟨2 * y + b, ?_⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(z - b) / 2, ?_⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by dsimp; field_simp; ring)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by dsimp; field_simp; ring) }
  · rw [WeierstrassCurve.Affine.equation_iff] at hy
    unfold fiberDiscriminant b
    linear_combination 4 * hy
  · rw [WeierstrassCurve.Affine.equation_iff]
    unfold b
    unfold fiberDiscriminant at hz
    field_simp
    linear_combination hz

private def equationSigma (W : WeierstrassCurve.Affine F) :
    {xy : F × F // W.Equation xy.1 xy.2} ≃ (Σ x : F, {y : F // W.Equation x y}) where
  toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, y, h⟩
  invFun := fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

/-- The trace uses all affine solutions and the single point at infinity. -/
theorem goodReductionTrace_eq_neg_sum (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (hF : ringChar F ≠ 2) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) =
      -∑ x : F, quadraticChar F (fiberDiscriminant W x) := by
  classical
  have pointCount : Nat.card W.Point =
      (∑ x : F, Fintype.card {y : F // W.Equation x y}) + 1 := by
    rw [Nat.card_congr (W.pointEquiv.trans (equationSigma W).optionCongr)]
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have fiberCount (x : F) :
      (Fintype.card {y : F // W.Equation x y} : ℤ) = quadraticChar F (fiberDiscriminant W x) + 1 := by
    rw [Fintype.card_congr (fiberEquiv W x hF)]
    simpa [Fintype.card_subtype, Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hF (fiberDiscriminant W x)
  rw [pointCount, Nat.cast_add, Nat.cast_sum]
  simp [fiberCount, Finset.sum_add_distrib]

end Field

/-- The good local Euler polynomial written directly in terms of the quadratic character. -/
theorem localPolynomial_eq_of_goodReduction
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    (good : (W.minimal R).HasGoodReduction R) (odd : ringChar (IsLocalRing.ResidueField R) ≠ 2) :
    W.localPolynomial R =
      1 + Polynomial.C (∑ x : IsLocalRing.ResidueField R,
        quadraticChar _ (fiberDiscriminant ((W.minimal R).reduction R).toAffine x)) *
        Polynomial.X + Polynomial.C (Fintype.card (IsLocalRing.ResidueField R) : ℤ) *
        Polynomial.X ^ 2 := by
  have : ((W.minimal R).reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp good
  have trace := goodReductionTrace_eq_neg_sum ((W.minimal R).reduction R).toAffine odd
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos good, Nat.card_eq_fintype_card, trace, map_neg, neg_mul, sub_neg_eq_add]

/-- The discriminant used by the independent coefficient computation for 234446.a1. -/
theorem fiberDiscriminant_234446 {F : Type*} [Field F] (x : F) :
    fiberDiscriminant (⟨1, -1, 0, -79, 289⟩ : WeierstrassCurve.Affine F) x =
      x * (x * (4 * x - 3) - 316) + 1156 := by
  unfold fiberDiscriminant
  change (1 * x + 0) ^ 2 + 4 * (x ^ 3 + -1 * x ^ 2 + -79 * x + 289) = _
  ring

end LeftToSolve.BSD
