-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic

/-!
# Counting nonsingular points on a nodal Weierstrass cubic

Projection from the origin identifies the nonsingular affine points of
`y² + axy + bx² = x³` with the slopes `m` for which `m² + am + b` is nonzero.
The point at infinity makes the total count `q + 1` minus the number of roots
of the slope polynomial over a field of size `q`.

For 234446.a1, the translated reductions have `(a,b) = (1,1)` at 2 and
`(a,b) = (1,-22775)` at 117223. The two counts give the bad-prime
Euler coefficients `a₂ = -1` and `a₁₁₇₂₂₃ = 1` by the local point-count formula.

Curve and Euler factors: https://www.lmfdb.org/L/2/234446/1.1/c1/0/2
-/

namespace LeftToSolve.BSD

open WeierstrassCurve

variable {F : Type*} [Field F]

def nodalModel (a b : F) : WeierstrassCurve.Affine F := ⟨a, -b, 0, 0, 0⟩

def slopePolynomial (a b m : F) : F := m ^ 2 + a * m + b

private theorem nonsingular_nodal_iff (a b x y : F) :
    (nodalModel a b).Nonsingular x y ↔ y ^ 2 + a * x * y + b * x ^ 2 = x ^ 3 ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  change (y ^ 2 + a * x * y + 0 * y = x ^ 3 + (-b) * x ^ 2 + 0 * x + 0) ∧
    (a * y - (3 * x ^ 2 + 2 * (-b) * x + 0) ≠ 0 ∨ 2 * y + a * x + 0 ≠ 0) ↔ _
  simp only [zero_mul, add_zero]
  constructor
  · rintro ⟨heq, hderiv⟩
    refine ⟨by linear_combination heq, ?_⟩
    intro hx
    subst x
    have hy : y = 0 := by
      by_contra hy
      exact pow_ne_zero 2 hy (by simpa using heq : y ^ 2 = 0)
    simp [hy] at hderiv
  · rintro ⟨heq, hx⟩
    refine ⟨by linear_combination heq, ?_⟩
    by_contra! hderiv
    have hx3 : x ^ 3 = 0 := by
      linear_combination 2 * heq - x * hderiv.1 - y * hderiv.2
    exact pow_ne_zero 3 hx hx3

private theorem slope_eq_x {a b x y : F}
    (h : y ^ 2 + a * x * y + b * x ^ 2 = x ^ 3) (hx : x ≠ 0) :
    slopePolynomial a b (y / x) = x := by
  unfold slopePolynomial
  field_simp [hx]
  linear_combination h

/-- Each non-tangent slope through the node gives a unique nonsingular affine point. -/
def nodalAffineEquivSlopes (a b : F) :
    {xy : F × F // (nodalModel a b).Nonsingular xy.1 xy.2} ≃
      {m : F // slopePolynomial a b m ≠ 0} where
  toFun p :=
    have hp := (nonsingular_nodal_iff a b p.val.1 p.val.2).mp p.property
    ⟨p.val.2 / p.val.1, (slope_eq_x hp.1 hp.2).trans_ne hp.2⟩
  invFun m := by
    let x := slopePolynomial a b m.val
    refine ⟨(x, m.val * x), (nonsingular_nodal_iff a b _ _).mpr ⟨?_, m.property⟩⟩
    dsimp only
    unfold x slopePolynomial
    ring
  left_inv p := by
    have hp := (nonsingular_nodal_iff a b p.val.1 p.val.2).mp p.property
    apply Subtype.ext
    apply Prod.ext
    · exact slope_eq_x hp.1 hp.2
    · change p.val.2 / p.val.1 * slopePolynomial a b (p.val.2 / p.val.1) = p.val.2
      rw [slope_eq_x hp.1 hp.2, div_mul_cancel₀ _ hp.2]
  right_inv m := by
    apply Subtype.ext
    change m.val * slopePolynomial a b m.val / slopePolynomial a b m.val = m.val
    exact mul_div_cancel_right₀ _ m.property

/-- The point count includes the point at infinity and excludes the node. -/
theorem nodalPointCount [Finite F] (a b : F) :
    Nat.card (nodalModel a b).Point = Nat.card F - Nat.card {m : F // slopePolynomial a b m = 0} + 1 := by
  classical
  rw [Nat.card_congr (nodalModel a b).nonsingularPointEquiv]
  change Nat.card (Option {xy : F × F // (nodalModel a b).Nonsingular xy.1 xy.2}) = _
  rw [Finite.card_option, Nat.card_congr (nodalAffineEquivSlopes a b)]
  let := Fintype.ofFinite F
  congr 1
  simpa only [Nat.card_eq_fintype_card] using (Fintype.card_subtype_compl (fun m : F ↦ slopePolynomial a b m = 0))

theorem nodalPointCount234446_at_two : Nat.card (nodalModel (1 : ZMod 2) 1).Point = 3 := by
  have hNoRoots : ∀ m : ZMod 2, slopePolynomial 1 1 m ≠ 0 := by decide
  have hCard : Nat.card {m : ZMod 2 // slopePolynomial 1 1 m = 0} = 0 :=
    Finite.card_eq_zero_iff.mpr ⟨fun m ↦ hNoRoots m.val m.property⟩
  rw [nodalPointCount, hCard]
  simp [Nat.card_eq_fintype_card, ZMod.card]

private instance factPrime117223 : Fact (Nat.Prime 117223) := ⟨by norm_num⟩

theorem nodalPointCount234446_at_117223 : Nat.card (nodalModel (1 : ZMod 117223) (-22775)).Point = 117222 := by
  have hsum : (16587 : ZMod 117223) + 100635 = -1 := by decide
  have hproduct : (16587 : ZMod 117223) * 100635 = -22775 := by decide
  have hroots : {m : ZMod 117223 | slopePolynomial 1 (-22775) m = 0} = {16587, 100635} := by
    ext m
    have hfactor : slopePolynomial 1 (-22775) m = (m - 16587) * (m - 100635) := by
      unfold slopePolynomial
      linear_combination m * hsum - hproduct
    change slopePolynomial 1 (-22775) m = 0 ↔ m = 16587 ∨ m = 100635
    rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hcard : Nat.card {m : ZMod 117223 // slopePolynomial 1 (-22775) m = 0} = 2 := by
    change ({m : ZMod 117223 | slopePolynomial 1 (-22775) m = 0} : Set (ZMod 117223)).ncard = 2
    rw [hroots, Set.ncard_pair (by decide)]
  rw [nodalPointCount, hcard]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end LeftToSolve.BSD
