-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Four independent points on 234446.a1

We prove that the four displayed rational points are linearly independent over
the integers. For each nonempty subset sum, an explicit prime rules out
halving by excluding every root of the monic duplication quartic in the
residue field. A separate cubic excludes rational 2-torsion, so a hypothetical
integer relation can be divided by two whenever all its coefficients are
even. The Mordell–Weil rank is therefore at least four.

The argument uses affine point addition on the rational model and the
integral root theorem for monic polynomials.
-/

open Polynomial
open scoped BigOperators

namespace LeftToSolve.BSD.RankLowerBound234446

/-- The integral model of the elliptic curve 234446.a1 over the rationals. -/
def curve : WeierstrassCurve.Affine ℚ := ⟨1, -1, 0, -79, 289⟩

instance : curve.IsElliptic := by
  rw [curve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem equation {x y : ℚ} (h : curve.Equation x y) :
    y ^ 2 + x * y = x ^ 3 - x ^ 2 - 79 * x + 289 := by
  have eq := (curve.equation_iff x y).mp h
  simp [curve] at eq
  linear_combination eq

private theorem noRationalRoot {p : ℕ} (P : ℤ[X]) (monic : P.Monic)
    (test : ∀ x : ZMod p, P.eval₂ (Int.castRingHom _) x ≠ 0) (x : ℚ) : aeval x P ≠ 0 := by
  intro h
  obtain ⟨n, hn, _⟩ := exists_integer_of_is_root_of_monic monic h
  have ev : P.eval n = 0 := by
    rw [hn, aeval_def, eval₂_hom] at h
    exact (IsFractionRing.injective ℤ ℚ) (by simpa using h)
  apply test n
  change P.eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) n) = 0
  rw [eval₂_hom, ev, map_zero]

private noncomputable def twoTorsionCubic : ℤ[X] :=
  X ^ 3 + (C (-3) * X ^ 2 + C (-1264) * X + C 18496)

private theorem eval_twoTorsionCubic {R : Type*} [CommRing R] (x : R) :
    twoTorsionCubic.eval₂ (Int.castRingHom R) x = x ^ 3 - 3 * x ^ 2 - 1264 * x + 18496 := by
  simp only [twoTorsionCubic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_eq_add_neg]
  ring

private theorem twoTorsionCubic_no_rat_root (x : ℚ) :
    x ^ 3 - 3 * x ^ 2 - 1264 * x + 18496 ≠ 0 := by
  have monic : twoTorsionCubic.Monic := by
    unfold twoTorsionCubic
    monicity!
  have test : ∀ z : ZMod 3, twoTorsionCubic.eval₂ (Int.castRingHom _) z ≠ 0 := by
    intro z
    rw [eval_twoTorsionCubic]
    fin_cases z <;> decide
  intro h
  apply noRationalRoot twoTorsionCubic monic test x
  change twoTorsionCubic.eval₂ (Int.castRingHom ℚ) x = 0
  rwa [eval_twoTorsionCubic]

private theorem y_ne_negY {x y : ℚ} (onCurve : curve.Equation x y) : y ≠ curve.negY x y := by
  intro hy
  simp [curve, WeierstrassCurve.Affine.negY] at hy
  have hy' : y = -x / 2 := by linarith
  have eq := equation onCurve
  rw [hy'] at eq
  apply twoTorsionCubic_no_rat_root (4 * x)
  linear_combination -64 * eq

/-- Doubling is injective at zero on the rational points of 234446.a1. -/
theorem noRationalTwoTorsion (P : curve.Point) (h : P + P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y onCurve =>
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (y_ne_negY onCurve.1)] at h
    cases h

private def xCoord : curve.Point → Option ℚ
  | .zero => none
  | .some x _ _ => some x

private theorem double_x_eq {a b : ℤ} (P : curve.Point)
    (hx : xCoord (P + P) = some ((a : ℚ) / (b : ℚ))) (hb : b ≠ 0) :
    ∃ x : ℚ, (b : ℚ) * (x ^ 4 + 158 * x ^ 2 - 2312 * x + 7108) =
      (a : ℚ) * (4 * x ^ 3 - 3 * x ^ 2 - 316 * x + 1156) := by
  cases P with
  | zero =>
    change (none : Option ℚ) = some _ at hx
    cases hx
  | some x y h =>
    let u : ℚ := 3 * x ^ 2 - 2 * x - 79 - y
    let v : ℚ := 2 * y + x
    have hy := y_ne_negY h.1
    have hv : v ≠ 0 := by
      intro hv
      apply hy
      simp [curve, WeierstrassCurve.Affine.negY]
      dsimp [v] at hv
      linarith
    have eq := equation h.1
    have den : v ^ 2 = 4 * x ^ 3 - 3 * x ^ 2 - 316 * x + 1156 := by
      dsimp [v]
      linear_combination 4 * eq
    have num : u ^ 2 + u * v + (1 - 2 * x) * v ^ 2 =
        x ^ 4 + 158 * x ^ 2 - 2312 * x + 7108 := by
      dsimp [u, v]
      linear_combination (3 - 8 * x) * eq
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at hx
    change some (curve.addX x x (curve.slope x x y y)) = some _ at hx
    have xEq := Option.some.inj hx
    rw [curve.slope_of_Y_ne rfl hy] at xEq
    simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, curve] at xEq
    have hx' : (u / v) ^ 2 + u / v + 1 - x - x = (a : ℚ) / (b : ℚ) := by
      convert xEq using 3
      dsimp [u, v]
      ring
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp [hv, hb'] at hx'
    refine ⟨x, ?_⟩
    rw [← den, ← num]
    linear_combination hx'

private noncomputable def halfPoly (a b : ℤ) : ℤ[X] :=
  X ^ 4 + (C (-4 * a) * X ^ 3 + C (158 * b ^ 2 + 3 * a * b) * X ^ 2 +
    C (-2312 * b ^ 3 + 316 * a * b ^ 2) * X + C (7108 * b ^ 4 - 1156 * a * b ^ 3))

private theorem halfPoly_monic (a b : ℤ) : (halfPoly a b).Monic := by
  unfold halfPoly
  monicity!

private theorem eval_halfPoly {R : Type*} [CommRing R] (a b : ℤ) (x : R) :
    (halfPoly a b).eval₂ (Int.castRingHom R) x =
    x ^ 4 + (-4 * (a : R) * x ^ 3 + (158 * (b : R) ^ 2 + 3 * (a : R) * (b : R)) * x ^ 2 +
      (-2312 * (b : R) ^ 3 + 316 * (a : R) * (b : R) ^ 2) * x +
      (7108 * (b : R) ^ 4 - 1156 * (a : R) * (b : R) ^ 3)) := by
  simp only [halfPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    Int.coe_castRingHom, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_neg,
    Int.cast_ofNat]

private theorem noDouble {p : ℕ} (a b : ℤ) (hb : b ≠ 0)
    (test : ∀ x : ZMod p, (halfPoly a b).eval₂ (Int.castRingHom _) x ≠ 0)
    (P : curve.Point) : xCoord (P + P) ≠ some ((a : ℚ) / (b : ℚ)) := by
  intro hx
  obtain ⟨x, h⟩ := double_x_eq P hx hb
  apply noRationalRoot (halfPoly a b) (halfPoly_monic a b) test ((b : ℚ) * x)
  change (halfPoly a b).eval₂ (Int.castRingHom ℚ) ((b : ℚ) * x) = 0
  rw [eval_halfPoly]
  linear_combination (b : ℚ) ^ 3 * h

/-- The four rational points displayed for 234446.a1 in the LMFDB. -/
def generators : Fin 4 → curve.Point :=
  ![.mk (by norm_num [WeierstrassCurve.Affine.equation_iff, curve] : curve.Equation 6 (-1)),
    .mk (by norm_num [WeierstrassCurve.Affine.equation_iff, curve] : curve.Equation 4 3),
    .mk (by norm_num [WeierstrassCurve.Affine.equation_iff, curve] : curve.Equation 5 (-2)),
    .mk (by norm_num [WeierstrassCurve.Affine.equation_iff, curve] : curve.Equation 8 7)]

private def subsetSum (mask : Fin 16) : curve.Point :=
  ∑ i : Fin 4, if mask.val.testBit i.val then generators i else 0

-- Row zero is unused for the empty sum. The other rows give the reduced
-- numerator and denominator of the x-coordinate and a prime witnessing
-- the absence of a root of its duplication quartic.
private def numerator : Fin 16 → ℤ :=
  ![6, 6, 4, -7, 5, -8, 12, 55, 8, 7, -9, 40, 0, 1, 23, 38]

private def denominator : Fin 16 → ℤ :=
  ![1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 1, 9, 1, 1, 4, 1]

private abbrev residuePrime : Fin 16 → ℕ :=
  ![5, 5, 5, 11, 11, 5, 5, 13, 11, 5, 5, 17, 13, 5, 5, 11]

private instance (mask : Fin 16) : NeZero (residuePrime mask) :=
  ⟨by fin_cases mask <;> decide⟩

private theorem denominator_ne_zero (mask : Fin 16) : denominator mask ≠ 0 := by
  fin_cases mask <;> decide

private theorem subsetSum_coordinates (mask : Fin 16) (nonempty : mask ≠ 0) :
    xCoord (subsetSum mask) = some ((numerator mask : ℚ) / (denominator mask : ℚ)) := by
  fin_cases mask <;> first | contradiction | decide +kernel

private theorem subsetSum_no_mod_roots (mask : Fin 16) :
    ∀ x : ZMod (residuePrime mask),
      (halfPoly (numerator mask) (denominator mask)).eval₂ (Int.castRingHom _) x ≠ 0 := by
  intro x
  rw [eval_halfPoly]
  revert x
  fin_cases mask <;> decide +kernel

private theorem subsetSum_not_double (mask : Fin 16) (nonempty : mask ≠ 0) (P : curve.Point) :
    P + P ≠ subsetSum mask := by
  intro h
  apply noDouble (numerator mask) (denominator mask) (denominator_ne_zero mask)
    (subsetSum_no_mod_roots mask) P
  rw [h, subsetSum_coordinates mask nonempty]

private def maskOf (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

private theorem maskOf_bits (a b c d : Bool) :
    (maskOf a b c d).val.testBit 0 = a ∧ (maskOf a b c d).val.testBit 1 = b ∧
    (maskOf a b c d).val.testBit 2 = c ∧ (maskOf a b c d).val.testBit 3 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem parityMask (bits : Fin 4 → Bool) :
    ∃ mask : Fin 16, ∀ i : Fin 4, mask.val.testBit i.val = bits i := by
  refine ⟨maskOf (bits 0) (bits 1) (bits 2) (bits 3), ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := maskOf_bits (bits 0) (bits 1) (bits 2) (bits 3)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem even_of_remainders_double (g : Fin 4 → ℤ) (P : curve.Point)
    (h : (∑ i, (g i % 2) • generators i) = P + P) : ∀ i, g i % 2 = 0 := by
  let bits (i : Fin 4) := decide (g i % 2 = 1)
  obtain ⟨mask, hmask⟩ := parityMask bits
  have hSum : subsetSum mask = P + P := by
    rw [← h, subsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmask i]
    rcases Int.emod_two_eq_zero_or_one (g i) with hz | ho
    · simp [bits, hz]
    · simp [bits, ho]
  have maskZero : mask = 0 := by
    by_contra nonempty
    exact subsetSum_not_double mask nonempty P hSum.symm
  intro i
  have bitZero := hmask i
  rw [maskZero] at bitZero
  rcases Int.emod_two_eq_zero_or_one (g i) with hz | ho
  · exact hz
  · simp [bits, ho] at bitZero

/-- The four specified rational points are linearly independent over the integers. -/
theorem generators_linearIndependent : LinearIndependent ℤ generators := by
  rw [Fintype.linearIndependent_iff]
  suffices descent : ∀ n (g : Fin 4 → ℤ), (∑ i, (g i).natAbs) = n →
      (∑ i, g i • generators i) = 0 → ∀ i, g i = 0 from
    fun g hg ↦ descent _ g rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g size relation
    let q (i : Fin 4) := g i / 2
    let S := ∑ i, q i • generators i
    have decomposition :
        (∑ i, g i • generators i) = (∑ i, (g i % 2) • generators i) + (S + S) := by
      dsimp [S]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have split : g i = g i % 2 + 2 * q i := by dsimp [q]; omega
      rw [← two_zsmul, ← mul_zsmul, ← add_zsmul, ← split]
    have relation' := decomposition ▸ relation
    have remainders : ∀ i, g i % 2 = 0 :=
      even_of_remainders_double g (-S) (by simpa using add_eq_zero_iff_eq_neg.mp relation')
    have halfRelation : S = 0 := noRationalTwoTorsion S (by simpa [remainders] using relation')
    have coeff (i : Fin 4) : g i = 2 * q i := by have := remainders i; dsimp [q]; omega
    have size' : n = 2 * ∑ i, (q i).natAbs := by
      rw [← size, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff i, Int.natAbs_mul]
      rfl
    intro i
    by_contra nonzero
    have nPos : 0 < n := by
      rw [← size]
      exact (Int.natAbs_pos.mpr nonzero).trans_le
        (Finset.single_le_sum (f := fun j : Fin 4 ↦ (g j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have smaller : (∑ i, (q i).natAbs) < n := by omega
    exact nonzero (by rw [coeff i, ih _ smaller q rfl halfRelation i, mul_zero])

/-- The rank lower bound, using finite generation of the rational point group. -/
theorem rank_at_least_four [Module.Finite ℤ curve.Point] :
    4 ≤ Module.finrank ℤ curve.Point := by
  simpa using generators_linearIndependent.fintype_card_le_finrank

end LeftToSolve.BSD.RankLowerBound234446
