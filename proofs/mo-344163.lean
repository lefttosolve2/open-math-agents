import OMAStatements.S_mo_344163
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

namespace Mo344163Proof

open OMA.S_mo_344163
open WeierstrassCurve (Affine)
open PowerSeries renaming constantCoeff → pCC, coeff → pCf, subst → pSb, HasSubst → pHS, map → pMp, C → pC, X → pX, coeff_zero_eq_constantCoeff_apply → pCf0, coeff_succ_X_mul → pCfSX, constantCoeff_X → pCCX, constantCoeff_C → pCCC
open MvPowerSeries renaming constantCoeff → mCC, coeff → mCf, subst → mSb, HasSubst → mHS, map → mMp, C → mC, X → mX, coeff_zero_eq_constantCoeff_apply → mCf0, constantCoeff_X → mCCX, constantCoeff_C → mCCC
open MvPolynomial renaming eval → mpE, map → mpM, aeval → mpA, C → mpC, X → mpX
open WeierstrassCurve.Affine (Point)
open Finsupp renaming single → fSg
open IsFractionRing renaming injective → frInj
open Finset.HasAntidiagonal renaming mem_antidiagonal → memAD
open OMA.S_mo_344163 renaming formalGroupLaw → FGL, weierstrassWIter → wWI, weierstrassW → wW, formalLambda → fLam, formalInv → fInv, geomInvOneSub → gInv, mvGeomInvOneAdd → mgInv, coeffSubring → cSub, coeffModel → cMod
open scoped Classical

private structure QGauss where
  re : ℚ
  im : ℚ

namespace QGauss

private lemma ext {a b : QGauss} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

private def iG : QGauss := ⟨0, 1⟩

private instance : Zero QGauss := ⟨⟨0, 0⟩⟩
private instance : One QGauss := ⟨⟨1, 0⟩⟩
private instance : Add QGauss := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg QGauss := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub QGauss := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul QGauss :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
private instance : Inv QGauss :=
  ⟨fun a =>
    let d := a.re ^ 2 + a.im ^ 2
    ⟨a.re / d, -a.im / d⟩⟩

@[simp] private lemma zero_re : (0 : QGauss).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QGauss).im = 0 := rfl
@[simp] private lemma one_re : (1 : QGauss).re = 1 := rfl
@[simp] private lemma one_im : (1 : QGauss).im = 0 := rfl
@[simp] private lemma iG_re : iG.re = 0 := rfl
@[simp] private lemma iG_im : iG.im = 1 := rfl
@[simp] private lemma add_re (a b : QGauss) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma add_im (a b : QGauss) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma neg_re (a : QGauss) : (-a).re = -a.re := rfl
@[simp] private lemma neg_im (a : QGauss) : (-a).im = -a.im := rfl
@[simp] private lemma sub_re (a b : QGauss) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma sub_im (a b : QGauss) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma mul_re (a b : QGauss) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma mul_im (a b : QGauss) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance : CommRing QGauss where
  add_assoc a b c := ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := ext (zero_add a.re) (zero_add a.im)
  add_zero a := ext (add_zero a.re) (add_zero a.im)
  neg_add_cancel a := ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm a b := ext (add_comm a.re b.re) (add_comm a.im b.im)
  mul_assoc a b c := ext (by dsimp only [mul_re, mul_im]; ring) (by dsimp only [mul_re, mul_im]; ring)
  one_mul a := ext (by change 1 * a.re - 0 * a.im = a.re; rw [one_mul, zero_mul, sub_zero])
    (by change 1 * a.im + 0 * a.re = a.im; rw [one_mul, zero_mul, add_zero])
  mul_one a := ext (by change a.re * 1 - a.im * 0 = a.re; rw [mul_one, mul_zero, sub_zero])
    (by change a.re * 0 + a.im * 1 = a.im; rw [mul_zero, mul_one, zero_add])
  left_distrib a b c := ext (by dsimp only [mul_re, mul_im, add_re, add_im]; ring)
    (by dsimp only [mul_re, mul_im, add_re, add_im]; ring)
  right_distrib a b c := ext (by dsimp only [mul_re, mul_im, add_re, add_im]; ring)
    (by dsimp only [mul_re, mul_im, add_re, add_im]; ring)
  zero_mul a := ext (by change 0 * a.re - 0 * a.im = 0; rw [zero_mul, zero_mul, sub_self])
    (by change 0 * a.im + 0 * a.re = 0; rw [zero_mul, zero_mul, add_zero])
  mul_zero a := ext (by change a.re * 0 - a.im * 0 = 0; rw [mul_zero, mul_zero, sub_self])
    (by change a.re * 0 + a.im * 0 = 0; rw [mul_zero, mul_zero, add_zero])
  mul_comm a b := ext (by dsimp only [mul_re, mul_im]; ring) (by dsimp only [mul_re, mul_im]; ring)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] private lemma natCast_re (n : ℕ) : (n : QGauss).re = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] private lemma natCast_im (n : ℕ) : (n : QGauss).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] private lemma intCast_re (n : ℤ) : (n : QGauss).re = n := by
  cases n <;> simp

@[simp] private lemma intCast_im (n : ℤ) : (n : QGauss).im = 0 := by
  cases n <;> simp
@[simp] private lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QGauss).re = n := natCast_re n
@[simp] private lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QGauss).im = 0 := natCast_im n

private lemma normSq_pos {a : QGauss} (ha : a ≠ 0) : 0 < a.re ^ 2 + a.im ^ 2 := by
  by_cases hr : a.re = 0
  · have hi : a.im ≠ 0 := fun hi => ha (ext hr hi)
    positivity
  · positivity

private instance : Field QGauss where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg re h)⟩
  mul_inv_cancel a ha := by
    have hd : a.re ^ 2 + a.im ^ 2 ≠ 0 := (normSq_pos ha).ne'
    exact ext (by change a.re * (a.re / _) - a.im * (-a.im / _) = 1
                  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_one_iff_eq hd]; ring)
      (by change a.re * (-a.im / _) + a.im * (a.re / _) = 0
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, show a.re * -a.im + a.im * a.re = 0 by ring, zero_div])
  inv_zero := ext (zero_div _) (by change -(0 : ℚ) / _ = 0; rw [neg_zero, zero_div])
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private instance : CharZero QGauss :=
  ⟨fun m n h => by exact_mod_cast (by simpa using congr_arg re h : (m : ℚ) = n)⟩

private instance : NumberField QGauss where
  to_charZero := inferInstance
  to_finiteDimensional :=
    let f : ℚ →+* QGauss :=
      { toFun := fun r => ⟨r, 0⟩
        map_one' := rfl
        map_mul' := fun _ _ => ext (by simp) (by simp)
        map_zero' := rfl
        map_add' := fun _ _ => ext (by simp) (by simp) }
    let e : (ℚ × ℚ) ≃ₗ[ℚ] QGauss :=
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun a => (a.re, a.im)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun q p => by
          have hq : algebraMap ℚ QGauss q = ⟨q, 0⟩ :=
            DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ QGauss) f) q
          change ⟨q * p.1, q * p.2⟩ = algebraMap ℚ QGauss q * ⟨p.1, p.2⟩
          rw [hq]; exact ext (by simp) (by simp) }
    Module.Finite.equiv e

private lemma iG_sq : iG ^ 2 = -1 := ext (by simp [sq]) (by simp [sq])
private noncomputable def toComplex : QGauss →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' a b := by simp; linear_combination (-a.im * b.im : ℂ) * Complex.I_sq
  map_zero' := by simp
  map_add' a b := by simp; ring

private noncomputable instance algebraComplex : Algebra QGauss ℂ := toComplex.toAlgebra

private lemma charZero_of_qgauss (L : Type*) [Field L] [Algebra QGauss L] : CharZero L :=
  ⟨fun m n h => Nat.cast_injective (R := QGauss) <|
    (algebraMap QGauss L).injective (by simpa only [map_natCast] using h)⟩

end QGauss

open QGauss

private lemma coeff_wIter_zero {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    ∀ k, ∀ m < 3, pCf m (wWI W k) = 0
  | 0, _, _ => by simp [wWI]
  | k + 1, m, hm => by
    have ih := coeff_wIter_zero W k
    have hw2 : ∀ j < 3, pCf j (wWI W k ^ 2) = 0 := fun j hj => by
      rw [sq, PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun p hp => by
        rw [ih p.1 (lt_of_le_of_lt (Nat.le_add_right _ _) ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp).trans_lt hj)),
          zero_mul]
    have hw3 : ∀ j < 3, pCf j (wWI W k ^ 3) = 0 := fun j hj => by
      rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun p hp => by
        rw [hw2 p.1 (lt_of_le_of_lt (Nat.le_add_right _ _) ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp).trans_lt hj)),
          zero_mul]
    have hzw : ∀ j < 3, pCf j (pX * wWI W k) = 0 :=
      fun j hj => by
        cases j with
        | zero => simp
        | succ j' => rw [pCfSX]; exact ih j' (by omega)
    have hz2w : ∀ j < 3, pCf j (pX ^ 2 * wWI W k) = 0 :=
      fun j hj => by
        rw [sq, mul_assoc]
        cases j with
        | zero => simp
        | succ j' => rw [pCfSX]; exact hzw j' (by omega)
    have hzw2 : ∀ j < 3, pCf j (pX * wWI W k ^ 2) = 0 :=
      fun j hj => by
        cases j with
        | zero => simp
        | succ j' => rw [pCfSX]; exact hw2 j' (by omega)
    have hz3 : pCf m (pX ^ 3 : PowerSeries S) = 0 := by
      rw [PowerSeries.coeff_X_pow]; exact if_neg (by omega)
    simp only [wWI, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      hz3, hzw m hm, hz2w m hm, hw2 m hm, hzw2 m hm, hw3 m hm, mul_zero, add_zero]

private lemma coeff_mul_congr_lt {S : Type*} [CommRing S] {a₁ a₂ b₁ b₂ : PowerSeries S} {n : ℕ}
    (ha0 : pCf 0 a₁ = 0) (hb0 : pCf 0 b₂ = 0)
    (ha : ∀ m < n, pCf m a₁ = pCf m a₂)
    (hb : ∀ m < n, pCf m b₁ = pCf m b₂) :
    pCf n (a₁ * b₁) = pCf n (a₂ * b₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · simp only [h1] at *
    by_cases hn : n = 0
    · subst hn; simp only [zero_add] at hsum; rw [hsum, ha0, zero_mul, hb0, mul_zero]
    · have ha20 : pCf 0 a₂ = 0 := by rw [← ha 0 (Nat.pos_of_ne_zero hn), ha0]
      rw [ha0, ha20, zero_mul, zero_mul]
  · by_cases h2 : p.2 = 0
    · simp only [h2] at *
      have hn : 0 < n := by omega
      have hb10 : pCf 0 b₁ = 0 := by rw [hb 0 hn, hb0]
      rw [hb10, hb0, mul_zero, mul_zero]
    · rw [ha p.1 (by omega), hb p.2 (by omega)]

private lemma coeff_wIter_stable {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    ∀ k m, m ≤ k → pCf m (wWI W k) =
      pCf m (wWI W (k + 1))
  | 0, m, hm => by
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    rw [coeff_wIter_zero W 0 0 (by omega), coeff_wIter_zero W 1 0 (by omega)]
  | k + 1, m, hm => by
    let wk := wWI W k
    let wk1 := wWI W (k + 1)
    have ih : ∀ j < m, pCf j wk = pCf j wk1 :=
      fun j hj => coeff_wIter_stable W k j (by omega)
    have h0k : pCf 0 wk = 0 := coeff_wIter_zero W k 0 (by omega)
    have h0k1 : pCf 0 wk1 = 0 := coeff_wIter_zero W (k + 1) 0 (by omega)
    have hzw : pCf m (pX * wk) =
        pCf m (pX * wk1) := by
      cases m with
      | zero => simp
      | succ m' => simp only [pCfSX]; exact ih m' (Nat.lt_succ_self _)
    have hz2w : pCf m (pX ^ 2 * wk) =
        pCf m (pX ^ 2 * wk1) := by
      rw [sq, mul_assoc, mul_assoc]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [pCfSX]
        cases m' with
        | zero => simp
        | succ m'' => simp only [pCfSX]; exact ih m'' (by omega)
    have hw2 : ∀ j ≤ m, pCf j (wk ^ 2) = pCf j (wk1 ^ 2) :=
      fun j hj => by
        rw [sq, sq]
        exact coeff_mul_congr_lt h0k h0k1 (fun i hi => ih i (by omega))
          (fun i hi => ih i (by omega))
    have hzw2 : pCf m (pX * wk ^ 2) =
        pCf m (pX * wk1 ^ 2) := by
      cases m with
      | zero => simp
      | succ m' => simp only [pCfSX]; exact hw2 m' (by omega)
    have hw3 : pCf m (wk ^ 3) = pCf m (wk1 ^ 3) := by
      rw [pow_succ, pow_succ]
      have h0sq : pCf 0 (wk ^ 2) = 0 := by
        rw [pCf0, map_pow,
          ← pCf0, h0k, zero_pow two_ne_zero]
      exact coeff_mul_congr_lt h0sq h0k1 (fun i hi => hw2 i (by omega)) ih
    have hstep1 : wWI W (k + 1) =
        pX ^ 3 + pC W.a₁ * (pX * wk) +
          pC W.a₂ * (pX ^ 2 * wk) + pC W.a₃ * wk ^ 2 +
          pC W.a₄ * (pX * wk ^ 2) + pC W.a₆ * wk ^ 3 := by
      simp only [wWI, wk, mul_assoc]
    have hstep2 : wWI W (k + 2) =
        pX ^ 3 + pC W.a₁ * (pX * wk1) +
          pC W.a₂ * (pX ^ 2 * wk1) + pC W.a₃ * wk1 ^ 2 +
          pC W.a₄ * (pX * wk1 ^ 2) + pC W.a₆ * wk1 ^ 3 := by
      change wWI W ((k + 1) + 1) = _
      simp only [wWI, wk1, mul_assoc]
    rw [hstep1, hstep2]
    simp only [map_add, PowerSeries.coeff_C_mul]
    rw [hzw, hz2w, hw2 m le_rfl, hzw2, hw3]

private lemma coeff_weierstrassW_eq {S : Type*} [CommRing S] (W : WeierstrassCurve S)
    {n k : ℕ} (h : n ≤ k) :
    pCf n (wW W) = pCf n (wWI W k) := by
  simp only [wW, PowerSeries.coeff_mk]
  induction h with
  | refl => rfl
  | @step j hnj ih => exact ih.trans (coeff_wIter_stable W j n hnj)

private lemma cf_wW_lt3 {S : Type*} [CommRing S] (W : WeierstrassCurve S)
    {m : ℕ} (hm : m < 3) : pCf m (wW W) = 0 := by
  rw [coeff_weierstrassW_eq W le_rfl]; exact coeff_wIter_zero W m m hm

private lemma cc_wW {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    pCC (wW W) = 0 := by
  rw [← pCf0]
  exact cf_wW_lt3 W (by omega)

private lemma coeff_three_weierstrassW {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    pCf 3 (wW W) = 1 := by
  rw [coeff_weierstrassW_eq W (le_refl 3)]
  have hw0 : ∀ j < 3, pCf j (wWI W 2) = 0 :=
    coeff_wIter_zero W 2
  have hw2 : ∀ j < 4, pCf j (wWI W 2 ^ 2) = 0 := fun j hj => by
    rw [sq, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun p hp => by
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h : p.1 < 3
      · rw [hw0 p.1 h, zero_mul]
      · rw [hw0 p.2 (by omega), mul_zero]
  have hw3 : pCf 3 (wWI W 2 ^ 3) = 0 := by
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun p hp => by
      rw [hw2 p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega), zero_mul]
  have hzw : pCf 3 (pX * wWI W 2) = 0 := by
    rw [pCfSX]; exact hw0 2 (by omega)
  have hz2w : pCf 3 (pX ^ 2 * wWI W 2) = 0 := by
    rw [sq, mul_assoc, pCfSX, pCfSX]
    exact hw0 1 (by omega)
  have hzw2 : pCf 3 (pX * wWI W 2 ^ 2) = 0 := by
    rw [pCfSX]; exact hw2 2 (by omega)
  have hz3 : pCf 3 (pX ^ 3 : PowerSeries S) = 1 := by
    rw [PowerSeries.coeff_X_pow, if_pos rfl]
  have hstep : wWI W 3 =
      pX ^ 3 + pC W.a₁ * (pX * wWI W 2) +
        pC W.a₂ * (pX ^ 2 * wWI W 2) +
        pC W.a₃ * wWI W 2 ^ 2 +
        pC W.a₄ * (pX * wWI W 2 ^ 2) +
        pC W.a₆ * wWI W 2 ^ 3 := by
    change wWI W (2 + 1) = _; simp only [wWI, mul_assoc]
  rw [hstep]
  simp only [map_add, PowerSeries.coeff_C_mul,
    hz3, hzw, hz2w, hw2 3 (by omega), hzw2, hw3, mul_zero, add_zero]

private lemma weierstrassW_eq {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    let w := wW W
    let z : PowerSeries S := pX
    w = z ^ 3 + pC W.a₁ * z * w + pC W.a₂ * z ^ 2 * w +
      pC W.a₃ * w ^ 2 + pC W.a₄ * z * w ^ 2 +
      pC W.a₆ * w ^ 3 := by
  ext n
  let w := wW W
  let wk := wWI W n
  have heq : ∀ j < n, pCf j w = pCf j wk :=
    fun j hj => coeff_weierstrassW_eq W (Nat.le_of_lt hj)
  have h0w : pCf 0 w = 0 := cf_wW_lt3 W (by omega)
  have h0k : pCf 0 wk = 0 := coeff_wIter_zero W n 0 (by omega)
  have hzw : pCf n (pX * w) =
      pCf n (pX * wk) := by
    cases n with
    | zero => simp
    | succ n' => simp only [pCfSX]; exact heq n' (Nat.lt_succ_self _)
  have hz2w : pCf n (pX ^ 2 * w) =
      pCf n (pX ^ 2 * wk) := by
    rw [sq, mul_assoc, mul_assoc]
    cases n with
    | zero => simp
    | succ n' =>
      simp only [pCfSX]
      cases n' with
      | zero => simp
      | succ n'' => simp only [pCfSX]; exact heq n'' (by omega)
  have hw2 : ∀ j ≤ n, pCf j (w ^ 2) = pCf j (wk ^ 2) :=
    fun j hj => by
      rw [sq, sq]
      exact coeff_mul_congr_lt h0w h0k (fun i hi => heq i (by omega))
        (fun i hi => heq i (by omega))
  have hzw2 : pCf n (pX * w ^ 2) =
      pCf n (pX * wk ^ 2) := by
    cases n with
    | zero => simp
    | succ n' => simp only [pCfSX]; exact hw2 n' (by omega)
  have hw3 : pCf n (w ^ 3) = pCf n (wk ^ 3) := by
    rw [pow_succ, pow_succ]
    have h0sq : pCf 0 (w ^ 2) = 0 := by
      rw [pCf0, map_pow,
        ← pCf0, h0w, zero_pow two_ne_zero]
    exact coeff_mul_congr_lt h0sq h0k (fun i hi => hw2 i (by omega)) heq
  rw [coeff_weierstrassW_eq W (Nat.le_succ n)]
  simp only [wWI, map_add, mul_assoc, PowerSeries.coeff_C_mul]
  rw [← hzw, ← hz2w, ← hw2 n le_rfl, ← hzw2, ← hw3]

private lemma weierstrassW_unique {S : Type*} [CommRing S] (W : WeierstrassCurve S)
    (v : PowerSeries S) (hv0 : pCC v = 0)
    (hveq : v = pX ^ 3 + pC W.a₁ * pX * v +
      pC W.a₂ * pX ^ 2 * v + pC W.a₃ * v ^ 2 +
      pC W.a₄ * pX * v ^ 2 + pC W.a₆ * v ^ 3) :
    v = wW W := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0v : pCf 0 v = 0 := by
      rwa [pCf0]
    have h0w : pCf 0 (wW W) = 0 := cf_wW_lt3 W (by omega)
    have hzw : pCf n (pX * v) =
        pCf n (pX * wW W) := by
      cases n with
      | zero => simp
      | succ n' => simp only [pCfSX]; exact ih n' (Nat.lt_succ_self _)
    have hz2w : pCf n (pX ^ 2 * v) =
        pCf n (pX ^ 2 * wW W) := by
      rw [sq, mul_assoc, mul_assoc]
      cases n with
      | zero => simp
      | succ n' =>
        simp only [pCfSX]
        cases n' with
        | zero => simp
        | succ n'' => simp only [pCfSX]; exact ih n'' (by omega)
    have hw2 : ∀ j ≤ n, pCf j (v ^ 2) =
        pCf j (wW W ^ 2) := fun j hj => by
      rw [sq, sq]
      exact coeff_mul_congr_lt h0v h0w (fun i hi => ih i (by omega))
        (fun i hi => ih i (by omega))
    have hzw2 : pCf n (pX * v ^ 2) =
        pCf n (pX * wW W ^ 2) := by
      cases n with
      | zero => simp
      | succ n' => simp only [pCfSX]; exact hw2 n' (by omega)
    have hw3 : pCf n (v ^ 3) = pCf n (wW W ^ 3) := by
      rw [pow_succ, pow_succ]
      have h0sq : pCf 0 (v ^ 2) = 0 := by
        rw [pCf0, map_pow, hv0, zero_pow two_ne_zero]
      exact coeff_mul_congr_lt h0sq h0w (fun i hi => hw2 i (by omega)) ih
    conv_lhs => rw [hveq]
    conv_rhs => rw [weierstrassW_eq W]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul]
    rw [hzw, hz2w, hw2 n le_rfl, hzw2, hw3]

private lemma map_weierstrassW {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (W : WeierstrassCurve S) :
    pMp f (wW W) = wW (W.map f) := by
  refine weierstrassW_unique (W.map f) _ ?_ ?_
  · rw [← pCf0, PowerSeries.coeff_map,
      pCf0, cc_wW, map_zero]
  · have h := congr_arg (pMp f) (weierstrassW_eq W)
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using h

private lemma coeff_pow_eq_zero_of_lt {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu : pCC u = 0) :
    ∀ {k n : ℕ}, n < k → pCf n (u ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h2 : p.2 = 0
    · simp only [h2] at *
      rw [pCf0, hu, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hu (show p.1 < k by omega), zero_mul]

private lemma geomInvOneSub_mul {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu : pCC u = 0) :
    (1 - u) * gInv u = 1 := by
  ext n
  have hmul : pCf n (u * gInv u) =
      ∑ k ∈ Finset.range n, pCf n (u ^ (k + 1)) := by
    rw [PowerSeries.coeff_mul]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        pCf p.1 u * pCf p.2 (gInv u) =
        ∑ k ∈ Finset.range n, pCf p.1 u * pCf p.2 (u ^ k) := by
      intro p hp
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · simp only [hp1] at *
        simp [pCf0, hu]
      · simp only [gInv, PowerSeries.coeff_mk, Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (show p.2 + 1 ≤ n by omega)) fun k _ hkn => ?_
        have hk2 : ¬ k < p.2 + 1 := Finset.mem_range.not.mp hkn
        rw [coeff_pow_eq_zero_of_lt hu (show p.2 < k by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', PowerSeries.coeff_mul]
  rw [sub_mul, one_mul, map_sub, hmul, gInv, PowerSeries.coeff_mk,
    Finset.sum_range_succ', pow_zero, add_sub_cancel_left]

private lemma cc_gInv {S : Type*} [CommRing S] (u : PowerSeries S) :
    pCC (gInv u) = 1 := by
  rw [← pCf0, gInv, PowerSeries.coeff_mk]
  simp

private lemma map_geomInvOneSub {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (u : PowerSeries S) :
    pMp f (gInv u) = gInv (pMp f u) := by
  ext n
  simp only [gInv, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [← PowerSeries.coeff_map, map_pow]

private lemma mvCoeff_pow_eq_zero_of_lt {S : Type*} [CommRing S] {u : MvPowerSeries (Fin 2) S}
    (hu : mCC u = 0) :
    ∀ {k : ℕ} {d : Fin 2 →₀ ℕ}, d 0 + d 1 < k → mCf d (u ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, d, h => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hs]
    have h1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hs]
    by_cases hp2 : p.2 = 0
    · simp only [hp2] at *
      rw [mCf0, hu, mul_zero]
    · have hpos : 0 < p.2 0 + p.2 1 := by
        by_contra hc
        refine hp2 (Finsupp.ext fun i => ?_)
        have h0' : p.2 0 = 0 := by omega
        have h1' : p.2 1 = 0 := by omega
        fin_cases i <;> assumption
      rw [mvCoeff_pow_eq_zero_of_lt hu (show p.1 0 + p.1 1 < k by omega), zero_mul]

private lemma mvGeomInvOneAdd_mul {S : Type*} [CommRing S] {u : MvPowerSeries (Fin 2) S}
    (hu : mCC u = 0) :
    (1 + u) * mgInv u = 1 := by
  have hnu : mCC (-u) = 0 := by rw [map_neg, hu, neg_zero]
  ext d
  have hmul : mCf d ((-u) * mgInv u) =
      ∑ k ∈ Finset.range (d 0 + d 1), mCf d ((-u) ^ (k + 1)) := by
    rw [MvPowerSeries.coeff_mul]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        mCf p.1 (-u) * mCf p.2 (mgInv u) =
        ∑ k ∈ Finset.range (d 0 + d 1),
          mCf p.1 (-u) * mCf p.2 ((-u) ^ k) := by
      intro p hp
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hd0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hs]
      have hd1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hs]
      by_cases hp1 : p.1 = 0
      · simp only [hp1] at *
        simp [mCf0, hnu]
      · have hpos : 0 < p.1 0 + p.1 1 := by
          by_contra hc
          refine hp1 (Finsupp.ext fun i => ?_)
          have h0' : p.1 0 = 0 := by omega
          have h1' : p.1 1 = 0 := by omega
          fin_cases i <;> assumption
        change mCf p.1 (-u) *
            (∑ k ∈ Finset.range (p.2 0 + p.2 1 + 1), mCf p.2 ((-u) ^ k)) = _
        rw [Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (show p.2 0 + p.2 1 + 1 ≤ d 0 + d 1 by omega)) fun k _ hkn => ?_
        have hk2 : ¬ k < p.2 0 + p.2 1 + 1 := Finset.mem_range.not.mp hkn
        rw [mvCoeff_pow_eq_zero_of_lt hnu (show p.2 0 + p.2 1 < k by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', MvPowerSeries.coeff_mul]
  have hrew : (1 + u) * mgInv u = mgInv u - (-u) * mgInv u := by
    ring
  rw [hrew, map_sub, hmul]
  change (∑ k ∈ Finset.range (d 0 + d 1 + 1), mCf d ((-u) ^ k)) - _ = _
  rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_left]

private lemma map_mvGeomInvOneAdd {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (u : MvPowerSeries (Fin 2) S) :
    mMp f (mgInv u) = mgInv (mMp f u) := by
  ext d
  change f (∑ k ∈ Finset.range (d 0 + d 1 + 1), mCf d ((-u) ^ k)) =
    ∑ k ∈ Finset.range (d 0 + d 1 + 1), mCf d ((-(mMp f u)) ^ k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [← MvPowerSeries.coeff_map, map_pow, map_neg]

private lemma cc_fInv {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    pCC (fInv W) = 0 := by
  simp [fInv]

private lemma coeff_one_formalInv {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    pCf 1 (fInv W) = -1 := by
  simp [fInv, neg_mul, pCfSX,
    pCf0, cc_gInv]

private lemma map_formalInv {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (W : WeierstrassCurve S) :
    pMp f (fInv W) = fInv (W.map f) := by
  simp [fInv, map_neg, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X,
    map_geomInvOneSub, map_weierstrassW, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]

private lemma map_formalLambda {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (W : WeierstrassCurve S) :
    mMp f (fLam W) = fLam (W.map f) := by
  ext d
  change f (pCf (d 0 + d 1 + 1) (wW W)) =
    pCf (d 0 + d 1 + 1) (wW (W.map f))
  rw [← map_weierstrassW, PowerSeries.coeff_map]

private lemma cc_fLam {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    mCC (fLam W) = 0 := by
  rw [← mCf0]
  change pCf 1 (wW W) = 0
  exact cf_wW_lt3 W (by omega)

private lemma formalLambda_mul_sub {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    let z₁ : MvPowerSeries (Fin 2) S := mX 0
    let z₂ : MvPowerSeries (Fin 2) S := mX 1
    fLam W * (z₂ - z₁) =
      pSb z₂ (wW W) - pSb z₁ (wW W) := by
  intro z₁ z₂
  have hs1 : pHS z₁ := PowerSeries.HasSubst.X 0
  have hs2 : pHS z₂ := PowerSeries.HasSubst.X 1
  have hsub : ∀ (i : Fin 2) (d : Fin 2 →₀ ℕ),
      mCf d (pSb (mX (R := S) i) (wW W)) =
        if d (1 - i) = 0 then pCf (d i) (wW W) else 0 := by
    intro i d
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
    rw [finsum_eq_single _ (d i)]
    · rw [MvPowerSeries.coeff_X_pow]
      by_cases h : d (1 - i) = 0
      · have hd : d = fSg i (d i) := by
          ext j; fin_cases i <;> fin_cases j <;> simp_all
        rw [if_pos h, if_pos hd, smul_eq_mul, mul_one]
      · have hd : d ≠ fSg i (d i) := by
          intro hc; apply h; rw [hc]
          fin_cases i <;> simp
        rw [if_neg h, if_neg hd, smul_eq_mul, mul_zero]
    · intro k hk
      rw [MvPowerSeries.coeff_X_pow, if_neg, smul_eq_mul, mul_zero]
      intro hc; apply hk; have := congr_arg (fun g : Fin 2 →₀ ℕ => g i) hc; simpa using this.symm
  have hXmul : ∀ (i : Fin 2) (g : MvPowerSeries (Fin 2) S) (d : Fin 2 →₀ ℕ),
      mCf d (mX i * g) =
        if fSg i 1 ≤ d then mCf (d - fSg i 1) g else 0 := by
    intro i g d
    rw [MvPowerSeries.coeff_mul]
    by_cases hle : fSg i 1 ≤ d
    · rw [if_pos hle, Finset.sum_eq_single (fSg i 1, d - fSg i 1)]
      · rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul]
      · intro p hp hne
        rw [MvPowerSeries.coeff_X]
        split_ifs with h1
        · exfalso; apply hne
          have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          refine Prod.ext h1 ?_
          ext j; have := congr_arg (fun q : Fin 2 →₀ ℕ => q j) hs
          simp only [h1, Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
        · exact zero_mul _
      · intro hn; exfalso; apply hn
        rw [memAD]
        exact add_tsub_cancel_of_le hle
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso; apply hle
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hs, h1]; exact le_self_add
      · exact zero_mul _
  ext d
  rw [mul_sub, map_sub, map_sub, mul_comm (fLam W) z₂, mul_comm (fLam W) z₁,
    hXmul 1 _ d, hXmul 0 _ d, hsub 1 d, hsub 0 d]
  have hw0 : pCf 0 (wW W) = 0 := cf_wW_lt3 W (by omega)
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · simp [h0, h1, hw0]
  · have h1m : fSg (1 : Fin 2) 1 ≤ d := by
      intro j; fin_cases j <;> (simp; try omega)
    have h0m : ¬ fSg (0 : Fin 2) 1 ≤ d := by
      intro hc; have := hc 0; simp [h0] at this
    rw [if_pos h1m, if_neg h0m]
    change pCf (((d - fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) + ((d - fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1)
      (wW W) - 0 = _
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, h0, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)]
    have h10 : d (1 - 1) = 0 := h0
    have h01 : d (1 - 0) ≠ 0 := h1
    rw [if_pos h10, if_neg h01, zero_tsub, zero_add, sub_zero, sub_zero,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)]
  · have h0m : fSg (0 : Fin 2) 1 ≤ d := by
      intro j; fin_cases j <;> (simp; try omega)
    have h1m : ¬ fSg (1 : Fin 2) 1 ≤ d := by
      intro hc; have := hc 1; simp [h1] at this
    rw [if_neg h1m, if_pos h0m]
    change 0 - pCf (((d - fSg (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) + ((d - fSg (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1)
      (wW W) = _
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, h1, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)]
    have h10 : d (1 - 1) ≠ 0 := h0
    have h01 : d (1 - 0) = 0 := h1
    rw [if_neg h10, if_pos h01, Nat.zero_sub, add_zero, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  · have h0m : fSg (0 : Fin 2) 1 ≤ d := by
      intro j; fin_cases j <;> (simp; try omega)
    have h1m : fSg (1 : Fin 2) 1 ≤ d := by
      intro j; fin_cases j <;> (simp; try omega)
    rw [if_pos h1m, if_pos h0m]
    change pCf (((d - fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) + ((d - fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1)
        (wW W) -
      pCf (((d - fSg (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) + ((d - fSg (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1)
        (wW W) = _
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm),
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
      show (1 : Fin 2) - 1 = 0 from rfl, show (1 : Fin 2) - 0 = 1 from rfl,
      if_neg h0, if_neg h1, sub_zero]
    rw [show d 0 - 0 + (d 1 - 1) + 1 = d 0 + d 1 by omega,
      show d 0 - 1 + (d 1 - 0) + 1 = d 0 + d 1 by omega, sub_self]

private lemma hasSubst_of_cc {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) :
    pHS a :=
  PowerSeries.HasSubst.of_constantCoeff_zero ha

private lemma subst_map_add {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f g : PowerSeries S) :
    pSb a (f + g) = pSb a f + pSb a g := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_add _ f g

private lemma subst_map_sub {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f g : PowerSeries S) :
    pSb a (f - g) = pSb a f - pSb a g := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_sub _ f g

private lemma subst_map_neg {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f : PowerSeries S) :
    pSb a (-f) = -pSb a f := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_neg _ f

private lemma subst_map_mul {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f g : PowerSeries S) :
    pSb a (f * g) = pSb a f * pSb a g := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_mul _ f g

private lemma subst_map_pow {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f : PowerSeries S) (n : ℕ) :
    pSb a (f ^ n) = pSb a f ^ n := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_pow _ f n

private lemma subst_map_one {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) :
    pSb a (1 : PowerSeries S) = 1 := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]; exact map_one _

private lemma subst_map_C {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (c : S) :
    pSb a (pC c) = mC c :=
by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha)]
  exact (PowerSeries.substAlgHom (hasSubst_of_cc ha)).commutes c

private lemma sub_wW_eq {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    (W : WeierstrassCurve S) {u : MvPowerSeries σ S} (hu0 : mCC u = 0) :
    let wu := pSb u (wW W)
    wu = u ^ 3 + mC W.a₁ * u * wu + mC W.a₂ * u ^ 2 * wu +
      mC W.a₃ * wu ^ 2 + mC W.a₄ * u * wu ^ 2 +
      mC W.a₆ * wu ^ 3 := by
  have h := congr_arg (fun f : PowerSeries S => pSb u f) (weierstrassW_eq W)
  simpa only [subst_map_add hu0, subst_map_mul hu0, subst_map_pow hu0, subst_map_C hu0,
    PowerSeries.subst_X (hasSubst_of_cc hu0)] using h

private lemma mhs_pair {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a₀ a₁ : MvPowerSeries σ S} (h₀ : mCC a₀ = 0)
    (h₁ : mCC a₁ = 0) :
    mHS (![a₀, a₁] : Fin 2 → MvPowerSeries σ S) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i <;> simpa

private lemma mvCoeff_pow_zero_deg {σ : Type*} {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0) :
    ∀ {k : ℕ} {d : σ →₀ ℕ}, (d.sum fun _ m => m) < k → mCf d (a ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, d, h => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : (p.1.sum fun _ m => m) + (p.2.sum fun _ m => m) = (d.sum fun _ m => m) := by
      rw [← hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases hp2 : p.2 = 0
    · simp only [hp2] at *; rw [mCf0, ha, mul_zero]
    · have hpos : 0 < (p.2.sum fun _ m => m) := by
        obtain ⟨i, hi⟩ : ∃ i, p.2 i ≠ 0 := by
          by_contra hc; push Not at hc; exact hp2 (Finsupp.ext hc)
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
      rw [mvCoeff_pow_zero_deg ha (show (p.1.sum fun _ m => m) < k by omega), zero_mul]

private lemma coeff_subst_eq_sum {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0)
    (f : PowerSeries S) (d : σ →₀ ℕ) :
    mCf d (pSb a f) =
      ∑ k ∈ Finset.range ((d.sum fun _ m => m) + 1),
        pCf k f * mCf d (a ^ k) := by
  rw [PowerSeries.coeff_subst (hasSubst_of_cc ha)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
  by_contra hle
  exact hk (by rw [mvCoeff_pow_zero_deg ha (show (d.sum fun _ m => m) < k by omega), mul_zero])

private lemma coeff_mvSubst_pair_eq_sum {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a₀ a₁ : MvPowerSeries σ S} (h₀ : mCC a₀ = 0)
    (h₁ : mCC a₁ = 0)
    (F : MvPowerSeries (Fin 2) S) (d : σ →₀ ℕ) :
    mCf d (mSb ![a₀, a₁] F) =
      ∑ p ∈ Finset.range ((d.sum fun _ m => m) + 1) ×ˢ Finset.range ((d.sum fun _ m => m) + 1),
        mCf (fSg 0 p.1 + fSg 1 p.2) F *
          mCf d (a₀ ^ p.1 * a₁ ^ p.2) := by
  let N := (d.sum fun _ m => m) + 1
  rw [MvPowerSeries.coeff_subst (mhs_pair h₀ h₁)]
  simp only [smul_eq_mul]
  have hprod : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun i m => (![a₀, a₁] : Fin 2 → MvPowerSeries σ S) i ^ m) =
        a₀ ^ e 0 * a₁ ^ e 1 := fun e => by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]; rfl
  let emb : ℕ × ℕ ↪ (Fin 2 →₀ ℕ) :=
    ⟨fun p => fSg 0 p.1 + fSg 1 p.2, fun p q h => by
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm),
        add_zero, zero_add] at h0 h1
      exact Prod.ext h0 h1⟩
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range N ×ˢ Finset.range N).map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ * mCf d ((emb p).prod _) = _
    rw [hprod]
    have he0 : (emb p) 0 = p.1 := by
      change ((fSg (0 : Fin 2) p.1 + fSg (1 : Fin 2) p.2 : Fin 2 →₀ ℕ)) 0 = p.1
      simp
    have he1 : (emb p) 1 = p.2 := by
      change ((fSg (0 : Fin 2) p.1 + fSg (1 : Fin 2) p.2 : Fin 2 →₀ ℕ)) 1 = p.2
      simp
    rw [he0, he1]; rfl
  · intro e he
    simp only [Function.mem_support, hprod, Finset.mem_coe, Finset.mem_map,
      Finset.mem_product, Finset.mem_range] at he ⊢
    refine ⟨(e 0, e 1), ⟨?_, ?_⟩, ?_⟩
    · by_contra hc
      apply he
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_zero fun q hq => ?_, mul_zero]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hdeg : (q.1.sum fun _ m => m) ≤ (d.sum fun _ m => m) := by
        rw [← hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; omega
      rw [mvCoeff_pow_zero_deg h₀ (by omega), zero_mul]
    · by_contra hc
      apply he
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_zero fun q hq => ?_, mul_zero]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hdeg : (q.2.sum fun _ m => m) ≤ (d.sum fun _ m => m) := by
        rw [← hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; omega
      rw [mvCoeff_pow_zero_deg h₁ (by omega), mul_zero]
    · ext i; fin_cases i
      · change ((fSg (0 : Fin 2) (e 0) + fSg (1 : Fin 2) (e 1) : Fin 2 →₀ ℕ)) 0 = e 0
        simp
      · change ((fSg (0 : Fin 2) (e 0) + fSg (1 : Fin 2) (e 1) : Fin 2 →₀ ℕ)) 1 = e 1
        simp

private lemma mp_pSb {σ : Type*} [Fintype σ] {S T : Type*}
    [CommRing S] [CommRing T] (φ : S →+* T)
    {a : MvPowerSeries σ S} (ha : mCC a = 0) (f : PowerSeries S) :
    mMp φ (pSb a f) =
      pSb (mMp φ a) (pMp φ f) := by
  have ha' : mCC (mMp φ a) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, ha, map_zero]
  ext d
  rw [MvPowerSeries.coeff_map, coeff_subst_eq_sum ha, coeff_subst_eq_sum ha', map_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [map_mul, PowerSeries.coeff_map, ← MvPowerSeries.coeff_map, map_pow]

private lemma mp_mSb {σ : Type*} [Fintype σ] {S T : Type*}
    [CommRing S] [CommRing T] (φ : S →+* T)
    {a₀ a₁ : MvPowerSeries σ S} (h₀ : mCC a₀ = 0)
    (h₁ : mCC a₁ = 0) (F : MvPowerSeries (Fin 2) S) :
    mMp φ (mSb ![a₀, a₁] F) =
      mSb ![mMp φ a₀, mMp φ a₁]
        (mMp φ F) := by
  have h₀' : mCC (mMp φ a₀) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, h₀, map_zero]
  have h₁' : mCC (mMp φ a₁) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, h₁, map_zero]
  ext d
  rw [MvPowerSeries.coeff_map, coeff_mvSubst_pair_eq_sum h₀ h₁,
    coeff_mvSubst_pair_eq_sum h₀' h₁', map_sum]
  refine Finset.sum_congr rfl fun p _ => by
    rw [map_mul, MvPowerSeries.coeff_map]
    congr 1
    rw [← MvPowerSeries.coeff_map, map_mul, map_pow, map_pow]

private lemma cc_sub0 {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a : MvPowerSeries σ S} (ha : mCC a = 0)
    {f : PowerSeries S} (hf : pCC f = 0) :
    mCC (pSb a f) = 0 := by
  rw [← mCf0, coeff_subst_eq_sum ha]
  simp [pCf0, hf]

private lemma cc_msub0 {σ : Type*} [Fintype σ] {S : Type*} [CommRing S]
    {a₀ a₁ : MvPowerSeries σ S} (h₀ : mCC a₀ = 0)
    (h₁ : mCC a₁ = 0)
    {F : MvPowerSeries (Fin 2) S} (hF : mCC F = 0) :
    mCC (mSb ![a₀, a₁] F) = 0 := by
  rw [← mCf0, coeff_mvSubst_pair_eq_sum h₀ h₁]
  simp [mCf0, hF]

private lemma cf1_sub {S : Type*} [CommRing S] {a f : PowerSeries S}
    (ha : pCC a = 0) :
    pCf 1 (pSb a f : PowerSeries S) =
      pCf 1 f * pCf 1 a := by
  change mCf (fSg () 1) (pSb a f) = _
  rw [coeff_subst_eq_sum ha]
  have hsum : ((fSg () 1 : Unit →₀ ℕ).sum fun _ m => m) = 1 := by simp
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  have h0 : mCf (fSg () 1) (1 : PowerSeries S) = 0 :=
    PowerSeries.coeff_one 1 |>.trans (if_neg one_ne_zero)
  rw [h0, mul_zero, zero_add]; rfl

private lemma constantCoeff_formalZ3 {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    let z₁ : MvPowerSeries (Fin 2) S := mX 0
    let z₂ : MvPowerSeries (Fin 2) S := mX 1
    let lam := fLam W
    let w₁ : MvPowerSeries (Fin 2) S := pSb z₁ (wW W)
    let nu := w₁ - lam * z₁
    let num := mC W.a₁ * lam + mC W.a₃ * lam ^ 2 +
      mC W.a₂ * nu + mC (2 * W.a₄) * lam * nu +
      mC (3 * W.a₆) * lam ^ 2 * nu
    let den := mC W.a₂ * lam + mC W.a₄ * lam ^ 2 +
      mC W.a₆ * lam ^ 3
    mCC (-z₁ - z₂ - num * mgInv den) = 0 := by
  have hw1 : mCC
      (pSb (mX (R := S) (0 : Fin 2)) (wW W)) = 0 :=
    cc_sub0 (by simp) (cc_wW W)
  simp [cc_fLam, hw1]

private lemma cc_fgl {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    mCC (FGL W) = 0 :=
  cc_sub0 (constantCoeff_formalZ3 W) (cc_fInv W)

private lemma map_formalGroupLaw {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (W : WeierstrassCurve S) :
    mMp φ (FGL W) = FGL (W.map φ) := by
  dsimp only [FGL]
  rw [mp_pSb φ (constantCoeff_formalZ3 W), map_formalInv]
  congr 1
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, MvPowerSeries.map_X,
    MvPowerSeries.map_C, map_formalLambda, map_mvGeomInvOneAdd,
    mp_pSb φ (show mCC
      (mX (R := S) (0 : Fin 2)) = 0 by simp),
    map_weierstrassW, map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

private lemma cf_sg_fgl {S : Type*} [CommRing S] (W : WeierstrassCurve S)
    (i : Fin 2) :
    mCf (fSg i 1) (FGL W) = 1 := by
  have hlam : mCf (fSg i 1) (fLam W) = 0 := by
    change pCf ((fSg i 1 : Fin 2 →₀ ℕ) 0 +
      (fSg i 1 : Fin 2 →₀ ℕ) 1 + 1) (wW W) = 0
    refine cf_wW_lt3 W ?_
    fin_cases i <;> simp
  have hw1 : mCf (fSg i 1)
      (pSb (mX (R := S) (0 : Fin 2)) (wW W)) = 0 := by
    rw [coeff_subst_eq_sum (by simp)]
    have hdeg : ((fSg i 1 : Fin 2 →₀ ℕ).sum fun _ m => m) = 1 := by simp
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      cf_wW_lt3 W (by omega), cf_wW_lt3 W (by omega)]
    simp
  have hmul0 : ∀ a b : MvPowerSeries (Fin 2) S,
      mCC a = 0 →
      mCf (fSg i 1) a = 0 →
      mCf (fSg i 1) (a * b) = 0 := fun a b ha0 ha1 => by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · simp only [hp1] at *; rw [mCf0, ha0, zero_mul]
    · have hpeq : p.1 = fSg i 1 := by
        ext j
        have hj := congr_arg (fun g : Fin 2 →₀ ℕ => g j) hs
        simp only [Finsupp.add_apply] at hj
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.single_eq_same] at hj ⊢
          by_contra hne
          have h0 : p.1 j = 0 := by omega
          apply hp1; ext k
          have hk := congr_arg (fun g : Fin 2 →₀ ℕ => g k) hs
          simp only [Finsupp.add_apply] at hk
          by_cases hkj : k = j
          · subst hkj; exact h0
          · rw [Finsupp.single_eq_of_ne hkj] at hk; simp only [Finsupp.coe_zero, Pi.zero_apply] at hk ⊢; omega
        · rw [Finsupp.single_eq_of_ne hji] at hj ⊢; omega
      rw [hpeq, ha1, zero_mul]
  let z₁ : MvPowerSeries (Fin 2) S := mX 0
  let z₂ : MvPowerSeries (Fin 2) S := mX 1
  let lam := fLam W
  let w₁ : MvPowerSeries (Fin 2) S := pSb z₁ (wW W)
  let nu := w₁ - lam * z₁
  let num := mC W.a₁ * lam + mC W.a₃ * lam ^ 2 +
    mC W.a₂ * nu + mC (2 * W.a₄) * lam * nu +
    mC (3 * W.a₆) * lam ^ 2 * nu
  let den := mC W.a₂ * lam + mC W.a₄ * lam ^ 2 +
    mC W.a₆ * lam ^ 3
  let z₃ := -z₁ - z₂ - num * mgInv den
  have hlam0 := cc_fLam W
  have hw10 : mCC w₁ = 0 :=
    cc_sub0 (by simp [z₁]) (cc_wW W)
  have hnu0 : mCC nu = 0 := by
    change mCC (w₁ - lam * z₁) = 0
    rw [map_sub, map_mul, hw10, hlam0, zero_mul, sub_zero]
  have hnu1 : mCf (fSg i 1) nu = 0 := by
    rw [map_sub, hw1, hmul0 lam z₁ hlam0 hlam, sub_zero]
  have hnum0 : mCC num = 0 := by
    have hlam0' : mCC lam = 0 := hlam0
    have : num = mC W.a₁ * lam + mC W.a₃ * (lam * lam) +
      mC W.a₂ * nu + mC (2 * W.a₄) * lam * nu +
      mC (3 * W.a₆) * (lam * lam) * nu := by simp only [num, sq]
    rw [this]; simp only [map_add, map_mul, hlam0', hnu0, mul_zero, add_zero]
  have hnum1 : mCf (fSg i 1) num = 0 := by
    have hll : mCf (fSg i 1) (lam ^ 2) = 0 := by
      rw [sq]; exact hmul0 lam lam hlam0 hlam
    have hln : mCf (fSg i 1) (lam * nu) = 0 :=
      hmul0 lam nu hlam0 hlam
    have hl2n : mCf (fSg i 1) (lam ^ 2 * nu) = 0 := by
      rw [sq, mul_assoc]; exact hmul0 lam _ hlam0 hlam
    have : num = mC W.a₁ * lam + mC W.a₃ * lam ^ 2 +
        mC W.a₂ * nu + mC (2 * W.a₄) * (lam * nu) +
        mC (3 * W.a₆) * (lam ^ 2 * nu) := by simp only [num, mul_assoc]
    have hlam' : mCf (fSg i 1) lam = 0 := hlam
    rw [this]
    simp only [map_add, MvPowerSeries.coeff_C_mul, hlam', hnu1, hll, hln, hl2n, mul_zero, add_zero]
  have hz31 : mCf (fSg i 1) z₃ = -1 := by
    change mCf (fSg i 1) (-z₁ - z₂ - num * mgInv den) = -1
    rw [map_sub, map_sub, map_neg, hmul0 num _ hnum0 hnum1, sub_zero]
    fin_cases i
    · change -mCf (fSg (0 : Fin 2) 1) (mX 0) -
        mCf (fSg (0 : Fin 2) 1) (mX 1) = -1
      rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl, if_neg]
      · ring
      · intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this
    · change -mCf (fSg (1 : Fin 2) 1) (mX 0) -
        mCf (fSg (1 : Fin 2) 1) (mX 1) = -1
      rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_neg, if_pos rfl]
      · ring
      · intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this
  change mCf (fSg i 1) (pSb z₃ (fInv W)) = 1
  rw [coeff_subst_eq_sum (constantCoeff_formalZ3 W)]
  have hdeg : ((fSg i 1 : Fin 2 →₀ ℕ).sum fun _ m => m) = 1 := by simp
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    pCf0, cc_fInv, zero_mul, zero_add,
    coeff_one_formalInv, hz31]
  ring

private lemma isFormalGroupEnd_of_map_inj {S T : Type*} [CommRing S] [CommRing T]
    {φ : S →+* T} (hφ : Function.Injective φ) (W : WeierstrassCurve S) (f : PowerSeries S)
    (h : IsFormalGroupEnd (FGL (W.map φ)) (pMp φ f)) :
    IsFormalGroupEnd (FGL W) f := by
  have hcc : pCC f = 0 := by
    apply hφ
    rw [← pCf0, ← PowerSeries.coeff_map,
      pCf0, h.1, map_zero]
  refine ⟨hcc, ?_⟩
  ext d
  apply hφ
  have hL : mMp φ (pSb (FGL W) f) =
      pSb (FGL (W.map φ)) (pMp φ f) := by
    rw [mp_pSb φ (cc_fgl W), map_formalGroupLaw]
  have hfX : ∀ j : Fin 2, mCC
      (pSb (mX (R := S) j) f) = 0 :=
    fun j => cc_sub0 (by simp) hcc
  have hR : mMp φ
      (mSb (![pSb (mX (R := S) (0 : Fin 2)) f,
        pSb (mX (R := S) (1 : Fin 2)) f]) (FGL W)) =
      mSb (![pSb (mX (R := T) (0 : Fin 2)) (pMp φ f),
        pSb (mX (R := T) (1 : Fin 2)) (pMp φ f)])
        (FGL (W.map φ)) := by
    have hX0 : mMp φ (pSb (mX (R := S) (0 : Fin 2)) f) =
        pSb (mX (R := T) (0 : Fin 2)) (pMp φ f) := by
      rw [mp_pSb φ (by simp), MvPowerSeries.map_X]
    have hX1 : mMp φ (pSb (mX (R := S) (1 : Fin 2)) f) =
        pSb (mX (R := T) (1 : Fin 2)) (pMp φ f) := by
      rw [mp_pSb φ (by simp), MvPowerSeries.map_X]
    have hvec : ![mMp φ (pSb (mX (R := S) 0) f),
        mMp φ (pSb (mX (R := S) 1) f)] =
        ![pSb (mX (R := T) (0 : Fin 2)) (pMp φ f),
          pSb (mX (R := T) (1 : Fin 2)) (pMp φ f)] := by
      ext j; fin_cases j <;> simp [hX0, hX1]
    have hm := mp_mSb φ (hfX 0) (hfX 1) (FGL W)
    rw [map_formalGroupLaw] at hm
    exact hm.trans (congr_arg (fun v => mSb v (FGL (W.map φ))) hvec)
  have htot := hL.trans (h.2.trans hR.symm)
  simpa only [MvPowerSeries.coeff_map] using congr_arg (mCf d) htot

private lemma fge_eq_cf1 {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) {f g : PowerSeries K}
    (hf : IsFormalGroupEnd (FGL W) f)
    (hg : IsFormalGroupEnd (FGL W) g)
    (h1 : pCf 1 f = pCf 1 g) :
    f = g := by
  let F := FGL W
  have hF0 : mCC F = 0 := cc_fgl W
  have hFX : mCf (fSg 0 1) F = 1 := cf_sg_fgl W 0
  have hFY : mCf (fSg 1 1) F = 1 := cf_sg_fgl W 1
  have hpow_bideg : ∀ (m : ℕ),
      mCf (fSg 0 m + fSg 1 1) (F ^ (m + 1)) =
        (m + 1 : K) := by
    intro m
    induction m with
    | zero => simp [hFY]
    | succ m ih =>
      let e : Fin 2 →₀ ℕ := fSg 0 (m + 1) + fSg 1 1
      let e' : Fin 2 →₀ ℕ := fSg 0 m + fSg 1 1
      have hdeg_e' : (e'.sum fun _ k => k) = m + 1 := by
        simp [e', Finsupp.sum_add_index']
      rw [pow_succ, MvPowerSeries.coeff_mul]
      have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e,
          p = (e', fSg 0 1) ∨ p = (fSg 0 (m + 1), fSg 1 1) ∨
            mCf p.1 (F ^ (m + 1)) * mCf p.2 F = 0 := by
        intro p hp
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have h0 : p.1 0 + p.2 0 = m + 1 := by
          have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hs; simpa [e] using this
        have h1' : p.1 1 + p.2 1 = 1 := by
          have := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hs; simpa [e] using this
        by_cases hp2 : p.2 = 0
        · right; right; rw [hp2, mCf0, hF0, mul_zero]
        · have hp2sum : 1 ≤ p.2 0 + p.2 1 := by
            by_contra hc; apply hp2
            have e0 : p.2 0 = 0 := by omega
            have e1 : p.2 1 = 0 := by omega
            ext i; fin_cases i <;> assumption
          by_cases hbig : 2 ≤ p.2 0 + p.2 1
          · right; right
            have hlt : (p.1.sum fun _ k => k) < m + 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; omega
            rw [mvCoeff_pow_zero_deg hF0 hlt, zero_mul]
          · by_cases hp21 : p.2 1 = 0
            · left; refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [e'] <;> omega)
            · right; left; refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp <;> omega)
      have hpow0 : ∀ k : ℕ, mCf (fSg 0 k) (F ^ k) = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, MvPowerSeries.coeff_mul,
            Finset.sum_eq_single (fSg 0 k, fSg 0 1)]
          · rw [ihk, hFX, mul_one]
          · intro q hq hne
            have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            have hq0 : q.1 0 + q.2 0 = k + 1 := by
              have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hqs; simpa using this
            have hq1 : q.1 1 + q.2 1 = 0 := by
              have := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hqs; simpa using this
            by_cases hq20 : q.2 0 = 0
            · have : q.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
              rw [this, mCf0, hF0, mul_zero]
            · by_cases hq21 : q.2 0 = 1
              · exfalso; apply hne
                refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp <;> omega)
              · have hlt : (q.1.sum fun _ r => r) < k := by
                  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; omega
                rw [mvCoeff_pow_zero_deg hF0 hlt, zero_mul]
          · intro hnot; exfalso; apply hnot
            rw [memAD, ← Finsupp.single_add]
      let pA : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := (e', fSg 0 1)
      let pB : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := (fSg 0 (m + 1), fSg 1 1)
      have hpA : pA ∈ Finset.HasAntidiagonal.antidiagonal e := by
        rw [memAD]; ext i; fin_cases i <;> simp [pA, e, e']
      have hpB : pB ∈ Finset.HasAntidiagonal.antidiagonal e := by
        rw [memAD]
      have hAB : pA ≠ pB := by
        intro hc; have := congr_arg (fun q => q.2 1) hc; simp [pA, pB] at this
      rw [← Finset.sum_subset (show ({pA, pB} : Finset _) ⊆ Finset.HasAntidiagonal.antidiagonal e by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption)]
      · rw [Finset.sum_pair hAB]; dsimp only [pA, pB]
        rw [ih, hFX, hpow0 (m + 1), hFY]; push_cast; ring
      · intro q hq hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hsplit q hq with h | h | h
        · exact absurd h hnot.1
        · exact absurd h hnot.2
        · exact h
  have hcoeff : ∀ n, pCf n f = pCf n g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 =>
        rw [pCf0,
          pCf0, hf.1, hg.1]
      | 1 => exact h1
      | m + 2 =>
        let e : Fin 2 →₀ ℕ := fSg 0 (m + 1) + fSg 1 1
        have hdeg : (e.sum fun _ k => k) = m + 2 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; simp [e]
        have hsubX : ∀ (u : PowerSeries K) (i : Fin 2) (k : ℕ) (d : Fin 2 →₀ ℕ),
            pCC u = 0 →
            (∀ j < m + 2, pCf j u = pCf j g) →
            d i < m + 2 →
            mCf d ((pSb (mX (R := K) i) u) ^ k) =
              mCf d ((pSb (mX (R := K) i) g) ^ k) := by
          intro u i k d hu0 hlt hdi
          induction k generalizing d with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hpi : p.1 i + p.2 i = d i := by
              have := congr_arg (fun q : Fin 2 →₀ ℕ => q i) hs; simpa using this
            rw [ihk p.1 (by omega)]
            congr 1
            rw [coeff_subst_eq_sum (by simp), coeff_subst_eq_sum (by simp)]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r < m + 2
            · rw [hlt r hr]
            · rw [MvPowerSeries.coeff_X_pow]
              have hne : p.2 ≠ fSg i r := by
                intro hc; have := congr_arg (fun q : Fin 2 →₀ ℕ => q i) hc
                simp at this; omega
              rw [if_neg hne, mul_zero, mul_zero]
        have hR : mCf e
            (mSb (![pSb (mX (R := K) (0 : Fin 2)) f,
              pSb (mX (R := K) (1 : Fin 2)) f]) F) =
            mCf e
            (mSb (![pSb (mX (R := K) (0 : Fin 2)) g,
              pSb (mX (R := K) (1 : Fin 2)) g]) F) := by
          have hf0 : ∀ i : Fin 2, mCC
              (pSb (mX (R := K) i) f) = 0 :=
            fun i => cc_sub0 (by simp) hf.1
          have hg0 : ∀ i : Fin 2, mCC
              (pSb (mX (R := K) i) g) = 0 :=
            fun i => cc_sub0 (by simp) hg.1
          rw [coeff_mvSubst_pair_eq_sum (hf0 0) (hf0 1),
            coeff_mvSubst_pair_eq_sum (hg0 0) (hg0 1)]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          have hq0 : q.1 0 ≤ m + 1 := by
            have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hs; simp [e] at this; omega
          have hq1 : q.2 1 ≤ 1 := by
            have := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hs; simp [e] at this; omega
          rw [hsubX f 0 p.1 q.1 hf.1 ih (by omega), hsubX f 1 p.2 q.2 hf.1 ih (by omega)]
        have hL := (congr_arg (mCf e) hf.2).trans
          (hR.trans (congr_arg (mCf e) hg.2).symm)
        rw [coeff_subst_eq_sum hF0, coeff_subst_eq_sum hF0, hdeg,
          Finset.sum_range_succ (n := m + 2), Finset.sum_range_succ (n := m + 2)] at hL
        have hsum_eq : ∑ k ∈ Finset.range (m + 2), pCf k f * mCf e (F ^ k) =
            ∑ k ∈ Finset.range (m + 2), pCf k g * mCf e (F ^ k) :=
          Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
        have hpb : mCf e (F ^ (m + 2)) = (m + 1 + 1 : K) := by
          have h := hpow_bideg (m + 1); push_cast at h; exact h
        change (∑ k ∈ Finset.range (m + 2), pCf k f * mCf e (F ^ k)) +
            pCf (m + 2) f * mCf e (F ^ (m + 2)) =
          (∑ k ∈ Finset.range (m + 2), pCf k g * mCf e (F ^ k)) +
            pCf (m + 2) g * mCf e (F ^ (m + 2)) at hL
        rw [hsum_eq, add_right_inj, hpb] at hL
        have hnz : (m + 1 + 1 : K) ≠ 0 := by exact_mod_cast (show m + 1 + 1 ≠ 0 by omega)
        exact mul_right_cancel₀ hnz hL
  ext n; exact hcoeff n

private noncomputable def seriesInvIter {S : Type*} [CommRing S] (u : PowerSeries S) :
    ℕ → PowerSeries S
  | 0 => 0
  | k + 1 => pX - pSb (seriesInvIter u k) (u - pX)

private lemma cc_seriesInvIter {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) :
    ∀ k, pCC (seriesInvIter u k) = 0
  | 0 => by simp [seriesInvIter]
  | k + 1 => by
    simp only [seriesInvIter, map_sub, pCCX, zero_sub, neg_eq_zero]
    exact cc_sub0 (cc_seriesInvIter hu0 k) (by simp [hu0])

private lemma coeff_seriesInvIter_stable {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1) :
    ∀ k m, m ≤ k → pCf m (seriesInvIter u k) =
      pCf m (seriesInvIter u (k + 1))
  | 0, m, hm => by
    have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
    simp [pCf0, cc_seriesInvIter hu0]
  | k + 1, m, hm => by
    have ih : ∀ j < m, pCf j (seriesInvIter u k) =
        pCf j (seriesInvIter u (k + 1)) :=
      fun j hj => coeff_seriesInvIter_stable hu0 hu1 k j (by omega)
    have hpow : ∀ r ≥ 2, ∀ n ≤ m, pCf n (seriesInvIter u k ^ r) =
        pCf n (seriesInvIter u (k + 1) ^ r) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ihr =>
        intro n hnm
        rw [pow_succ, pow_succ]
        have h0a : pCf 0 (seriesInvIter u k ^ r) = 0 := by
          rw [pCf0, map_pow, cc_seriesInvIter hu0,
            zero_pow (by omega)]
        have h0b : pCf 0 (seriesInvIter u (k + 1)) = 0 := by
          rw [pCf0, cc_seriesInvIter hu0]
        refine coeff_mul_congr_lt h0a h0b (fun j hj => ?_) (fun j hj => ih j (by omega))
        by_cases hr1 : r = 1
        · subst hr1; simp only [pow_one]; exact ih j (by omega)
        · exact ihr (by omega) j (by omega)
    have hs1 : seriesInvIter u (k + 1) =
        pX - pSb (seriesInvIter u k) (u - pX) := rfl
    have hs2 : seriesInvIter u (k + 2) =
        pX - pSb (seriesInvIter u (k + 1)) (u - pX) := rfl
    rw [hs1, hs2, map_sub, map_sub, sub_right_inj]
    change mCf (fSg () m) _ =
      mCf (fSg () m) _
    rw [coeff_subst_eq_sum (cc_seriesInvIter hu0 k),
      coeff_subst_eq_sum (cc_seriesInvIter hu0 (k + 1))]
    refine Finset.sum_congr rfl fun r _ => ?_
    match r with
    | 0 => simp [pCf0, hu0]
    | 1 => simp [hu1]
    | r + 2 =>
      congr 1
      exact hpow (r + 2) (by omega) m le_rfl

private noncomputable def seriesInv {S : Type*} [CommRing S] (u : PowerSeries S) :
    PowerSeries S :=
  PowerSeries.mk fun n => pCf n (seriesInvIter u n)

private lemma coeff_seriesInv_eq {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1)
    {n k : ℕ} (h : n ≤ k) :
    pCf n (seriesInv u) = pCf n (seriesInvIter u k) := by
  simp only [seriesInv, PowerSeries.coeff_mk]
  induction h with
  | refl => rfl
  | @step j hnj ih => exact ih.trans (coeff_seriesInvIter_stable hu0 hu1 j n hnj)

private lemma constantCoeff_seriesInv {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1) :
    pCC (seriesInv u) = 0 := by
  rw [← pCf0, coeff_seriesInv_eq hu0 hu1 le_rfl,
    pCf0, cc_seriesInvIter hu0]

private lemma subst_seriesInv_right {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1) :
    (pSb (seriesInv u) u : PowerSeries S) = pX := by
  have hv0 : pCC (seriesInv u) = 0 := constantCoeff_seriesInv hu0 hu1
  have hfix : seriesInv u =
      pX - pSb (seriesInv u) (u - pX) := by
    ext n
    have heq : ∀ j < n, pCf j (seriesInv u) =
        pCf j (seriesInvIter u n) :=
      fun j hj => coeff_seriesInv_eq hu0 hu1 (Nat.le_of_lt hj)
    have hpow : ∀ r ≥ 2, ∀ m ≤ n, pCf m (seriesInv u ^ r) =
        pCf m (seriesInvIter u n ^ r) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ihr =>
        intro m hm
        rw [pow_succ, pow_succ]
        have h0a : pCf 0 (seriesInv u ^ r) = 0 := by
          rw [pCf0, map_pow, hv0, zero_pow (by omega)]
        have h0b : pCf 0 (seriesInvIter u n) = 0 := by
          rw [pCf0, cc_seriesInvIter hu0]
        refine coeff_mul_congr_lt h0a h0b (fun j hj => ?_) (fun j hj => heq j (by omega))
        by_cases hr1 : r = 1
        · subst hr1; simp only [pow_one]; exact heq j (by omega)
        · exact ihr (by omega) j (by omega)
    rw [coeff_seriesInv_eq hu0 hu1 (Nat.le_succ n)]
    simp only [seriesInvIter, map_sub, sub_right_inj]
    change mCf (fSg () n) _ =
      mCf (fSg () n) _
    rw [coeff_subst_eq_sum (cc_seriesInvIter hu0 n), coeff_subst_eq_sum hv0]
    refine Finset.sum_congr rfl fun r _ => ?_
    match r with
    | 0 => simp [pCf0, hu0]
    | 1 => simp [hu1]
    | r + 2 => congr 1; exact (hpow (r + 2) (by omega) n le_rfl).symm
  have hsub : (pSb (seriesInv u) (u - pX) : PowerSeries S) =
      pSb (seriesInv u) u - seriesInv u := by
    rw [subst_map_sub hv0, PowerSeries.subst_X (hasSubst_of_cc hv0)]
  linear_combination hfix - hsub

private lemma coeff_one_seriesInv {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1) :
    pCf 1 (seriesInv u) = 1 := by
  have h := congr_arg (pCf 1) (subst_seriesInv_right hu0 hu1)
  rw [cf1_sub (constantCoeff_seriesInv hu0 hu1), hu1, one_mul,
    PowerSeries.coeff_one_X] at h
  exact h

private lemma subst_seriesInv_left {S : Type*} [CommRing S] {u : PowerSeries S}
    (hu0 : pCC u = 0) (hu1 : pCf 1 u = 1) :
    (pSb u (seriesInv u) : PowerSeries S) = pX := by
  let v := seriesInv u
  have hv0 : pCC v = 0 := constantCoeff_seriesInv hu0 hu1
  have hv1 : pCf 1 v = 1 := coeff_one_seriesInv hu0 hu1
  let w := seriesInv v
  have hw0 : pCC w = 0 := constantCoeff_seriesInv hv0 hv1
  have hvw : (pSb w v : PowerSeries S) = pX :=
    subst_seriesInv_right hv0 hv1
  have huv : (pSb v u : PowerSeries S) = pX :=
    subst_seriesInv_right hu0 hu1
  have hu_eq_w : u = w := by
    have hself : (pSb (pX : PowerSeries S) u : PowerSeries S) = u := by
      ext n
      change mCf (fSg () n) _ = _
      rw [coeff_subst_eq_sum pCCX, Finset.sum_eq_single n]
      · change pCf n u * pCf n (pX ^ n) = _
        rw [PowerSeries.coeff_X_pow_self, mul_one]
      · intro k _ hkn
        change pCf k u * pCf n (pX ^ k) = 0
        rw [PowerSeries.coeff_X_pow, if_neg hkn.symm, mul_zero]
      · simp
    calc u = pSb (pX : PowerSeries S) u := hself.symm
      _ = pSb (pSb w v : PowerSeries S) u := by rw [hvw]
      _ = pSb w (pSb v u : PowerSeries S) :=
          (PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hv0) (hasSubst_of_cc hw0) u).symm
      _ = (pSb w (pX : PowerSeries S) : PowerSeries S) := by rw [huv]
      _ = w := PowerSeries.subst_X (hasSubst_of_cc hw0)
  simpa only [← hu_eq_w] using hvw

private noncomputable def weierstrassWUnit {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    PowerSeries S :=
  PowerSeries.mk fun n => pCf (n + 3) (wW W)

private lemma weierstrassW_eq_X_pow_three_mul {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    wW W = pX ^ 3 * weierstrassWUnit W := by
  ext n
  rw [show (pX : PowerSeries S) ^ 3 * weierstrassWUnit W =
    pX * (pX * (pX * weierstrassWUnit W)) by ring]
  match n with
  | 0 => simp [cf_wW_lt3 W (show 0 < 3 by omega)]
  | 1 => simp [cf_wW_lt3 W (show 1 < 3 by omega)]
  | 2 => simp [cf_wW_lt3 W (show 2 < 3 by omega)]
  | m + 3 =>
    simp [pCfSX, weierstrassWUnit]

private lemma constantCoeff_weierstrassWUnit {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    pCC (weierstrassWUnit W) = 1 := by
  rw [← pCf0, weierstrassWUnit, PowerSeries.coeff_mk]
  exact coeff_three_weierstrassW W

private lemma sub_wW_ne0 {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    {u : MvPowerSeries σ K} (hu0 : mCC u = 0)
    (hu : u ≠ 0) (W : WeierstrassCurve K) :
    pSb u (wW W) ≠ 0 := by
  have hfac : pSb u (wW W) =
      u ^ 3 * pSb u (weierstrassWUnit W) := by
    conv_lhs => rw [weierstrassW_eq_X_pow_three_mul W]
    rw [subst_map_mul hu0, subst_map_pow hu0, PowerSeries.subst_X (hasSubst_of_cc hu0)]
  rw [hfac]
  refine mul_ne_zero (pow_ne_zero 3 hu) fun hc => ?_
  have h1 : mCC (pSb u (weierstrassWUnit W)) = 1 := by
    rw [← mCf0, coeff_subst_eq_sum hu0]
    simp [pCf0, constantCoeff_weierstrassWUnit]
  rw [hc, map_zero] at h1
  exact zero_ne_one h1

private lemma formalPt_equation {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) {u : MvPowerSeries σ K}
    (hu0 : mCC u = 0) (hu : u ≠ 0) :
    let L := FractionRing (MvPowerSeries σ K)
    let ι := algebraMap (MvPowerSeries σ K) L
    let wu := pSb u (wW W)
    (W.toAffine.baseChange L).Equation (ι u / ι wu) (-1 / ι wu) := by
  intro L ι wu
  have hwu : ι wu ≠ 0 :=
    mt (fun h => frInj (MvPowerSeries σ K) L (h.trans (map_zero _).symm))
      (sub_wW_ne0 hu0 hu W)
  have heq : wu = u ^ 3 + mC W.a₁ * u * wu + mC W.a₂ * u ^ 2 * wu +
      mC W.a₃ * wu ^ 2 + mC W.a₄ * u * wu ^ 2 +
      mC W.a₆ * wu ^ 3 := sub_wW_eq W hu0
  have hι : ι wu = ι u ^ 3 + algebraMap K L W.a₁ * ι u * ι wu +
      algebraMap K L W.a₂ * ι u ^ 2 * ι wu + algebraMap K L W.a₃ * ι wu ^ 2 +
      algebraMap K L W.a₄ * ι u * ι wu ^ 2 + algebraMap K L W.a₆ * ι wu ^ 3 := by
    have h := congr_arg ι heq
    have hC : ∀ c : K, ι (mC c) = algebraMap K L c := fun _ => rfl
    simpa only [map_add, map_mul, map_pow, hC] using h
  rw [Affine.equation_iff]
  change (-1 / ι wu) ^ 2 + algebraMap K L W.a₁ * (ι u / ι wu) * (-1 / ι wu) +
      algebraMap K L W.a₃ * (-1 / ι wu) =
    (ι u / ι wu) ^ 3 + algebraMap K L W.a₂ * (ι u / ι wu) ^ 2 +
      algebraMap K L W.a₄ * (ι u / ι wu) + algebraMap K L W.a₆
  apply mul_left_cancel₀ (pow_ne_zero 3 hwu)
  have hc : ∀ x : L, x / ι wu * ι wu = x := fun x => div_mul_cancel₀ x hwu
  have hL : ((-1 / ι wu) ^ 2 + algebraMap K L W.a₁ * (ι u / ι wu) * (-1 / ι wu) +
        algebraMap K L W.a₃ * (-1 / ι wu)) * ι wu ^ 3 =
      ι wu - algebraMap K L W.a₁ * ι u * ι wu - algebraMap K L W.a₃ * ι wu ^ 2 := by
    calc ((-1 / ι wu) ^ 2 + algebraMap K L W.a₁ * (ι u / ι wu) * (-1 / ι wu) +
          algebraMap K L W.a₃ * (-1 / ι wu)) * ι wu ^ 3
        = (-1 / ι wu * ι wu) ^ 2 * ι wu +
          algebraMap K L W.a₁ * (ι u / ι wu * ι wu) * (-1 / ι wu * ι wu) * ι wu +
          algebraMap K L W.a₃ * (-1 / ι wu * ι wu) * ι wu ^ 2 := by ring
      _ = _ := by rw [hc, hc]; ring
  have hR : ((ι u / ι wu) ^ 3 + algebraMap K L W.a₂ * (ι u / ι wu) ^ 2 +
        algebraMap K L W.a₄ * (ι u / ι wu) + algebraMap K L W.a₆) * ι wu ^ 3 =
      ι u ^ 3 + algebraMap K L W.a₂ * ι u ^ 2 * ι wu + algebraMap K L W.a₄ * ι u * ι wu ^ 2 +
        algebraMap K L W.a₆ * ι wu ^ 3 := by
    calc ((ι u / ι wu) ^ 3 + algebraMap K L W.a₂ * (ι u / ι wu) ^ 2 +
          algebraMap K L W.a₄ * (ι u / ι wu) + algebraMap K L W.a₆) * ι wu ^ 3
        = (ι u / ι wu * ι wu) ^ 3 + algebraMap K L W.a₂ * (ι u / ι wu * ι wu) ^ 2 * ι wu +
          algebraMap K L W.a₄ * (ι u / ι wu * ι wu) * ι wu ^ 2 +
          algebraMap K L W.a₆ * ι wu ^ 3 := by ring
      _ = _ := by rw [hc]
  rw [mul_comm (ι wu ^ 3), hL, mul_comm (ι wu ^ 3), hR]; linear_combination hι

private lemma ns_of_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {x y : L}
    (heq : (W.toAffine.baseChange L).Equation x y) :
    (W.toAffine.baseChange L).Nonsingular x y := by
  have : (W.toAffine.baseChange L).IsElliptic := by
    refine ⟨?_⟩
    have hu : IsUnit (algebraMap K L W.Δ) := hW.isUnit.map (algebraMap K L)
    change IsUnit (W.map (algebraMap K L)).Δ
    rw [WeierstrassCurve.map_Δ]; exact hu
  exact Affine.equation_iff_nonsingular.mp heq

private noncomputable def fPt {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {u : MvPowerSeries σ K}
    (hu0 : mCC u = 0) (hu : u ≠ 0) :
    (W.toAffine.baseChange (FractionRing (MvPowerSeries σ K))).Point :=
  let ι := algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
  let wu := pSb u (wW W)
  Point.some (ι u / ι wu) (-1 / ι wu)
    (ns_of_eq W hW (formalPt_equation W hu0 hu))

private lemma formalPt_eq_of_x_div_y {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {u v : MvPowerSeries σ K}
    (hu0 : mCC u = 0) (hu : u ≠ 0)
    (hv0 : mCC v = 0) (hv : v ≠ 0)
    (hpt : fPt W hW hu0 hu = fPt W hW hv0 hv) :
    u = v := by
  let L := FractionRing (MvPowerSeries σ K)
  let ι := algebraMap (MvPowerSeries σ K) L
  have hinj := frInj (MvPowerSeries σ K) L
  have hwu : ι (pSb u (wW W)) ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hu0 hu W)
  have hwv : ι (pSb v (wW W)) ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hv0 hv W)
  simp only [fPt, Point.some.injEq] at hpt
  apply hinj
  have h1 : -(ι u / ι (pSb u (wW W))) /
      (-1 / ι (pSb u (wW W))) = ι u := by
    rw [← neg_div, div_div_div_cancel_right₀ hwu, neg_div_neg_eq, div_one]
  have h2 : -(ι v / ι (pSb v (wW W))) /
      (-1 / ι (pSb v (wW W))) = ι v := by
    rw [← neg_div, div_div_div_cancel_right₀ hwv, neg_div_neg_eq, div_one]
  rw [← h1, ← h2, hpt.1, hpt.2]

private lemma formalPt_neg {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {u : MvPowerSeries σ K}
    (hu0 : mCC u = 0) (hu : u ≠ 0) :
    let u' := pSb u (fInv W)
    ∃ (hu'0 : mCC u' = 0) (hu' : u' ≠ 0),
      -fPt W hW hu0 hu = fPt W hW hu'0 hu' := by
  let d := (1 : MvPowerSeries σ K) -
    (mC W.a₁ * u + mC W.a₃ * pSb u (wW W))
  let dinv := pSb u
    (gInv (pC W.a₁ * pX + pC W.a₃ * wW W))
  have hsub_arg0 : pCC
      (pC W.a₁ * pX + pC W.a₃ * wW W) = 0 := by
    simp [cc_wW]
  have hd_mul : d * dinv = 1 := by
    have h := congr_arg (fun f : PowerSeries K => pSb u f)
      (geomInvOneSub_mul hsub_arg0)
    simpa only [d, dinv, subst_map_mul hu0, subst_map_sub hu0, subst_map_one hu0,
      subst_map_add hu0, subst_map_C hu0, PowerSeries.subst_X (hasSubst_of_cc hu0)] using h
  have hu'eq : pSb u (fInv W) = -u * dinv := by
    simp only [fInv, subst_map_mul hu0, subst_map_neg hu0,
      PowerSeries.subst_X (hasSubst_of_cc hu0), dinv]
  have hu'0 : mCC (pSb u (fInv W)) = 0 :=
    cc_sub0 hu0 (cc_fInv W)
  have hdinv_ne : dinv ≠ 0 := fun hc => by rw [hc, mul_zero] at hd_mul; exact zero_ne_one hd_mul
  have hu' : pSb u (fInv W) ≠ 0 := by
    rw [hu'eq]; exact mul_ne_zero (neg_ne_zero.mpr hu) hdinv_ne
  refine ⟨hu'0, hu', ?_⟩
  let wu := pSb u (wW W)

  have hw_inv : pSb (fInv W) (wW W) =
      -wW W * gInv
        (pC W.a₁ * pX + pC W.a₃ * wW W) := by
    let g := gInv
      (pC W.a₁ * pX + pC W.a₃ * wW W)
    let D := (1 : PowerSeries K) -
      (pC W.a₁ * pX + pC W.a₃ * wW W)
    have hDg : D * g = 1 := geomInvOneSub_mul hsub_arg0
    let z : PowerSeries K := pX
    let w := wW W
    let fi := fInv W
    have hfi0 : pCC fi = 0 := cc_fInv W
    have hfi_eq : fi = -z * g := rfl
    have hdiff : ∀ (v₁ v₂ : PowerSeries K),
        pCC v₁ = 0 → pCC v₂ = 0 →
        v₁ = fi ^ 3 + pC W.a₁ * fi * v₁ + pC W.a₂ * fi ^ 2 * v₁ +
          pC W.a₃ * v₁ ^ 2 + pC W.a₄ * fi * v₁ ^ 2 +
          pC W.a₆ * v₁ ^ 3 →
        v₂ = fi ^ 3 + pC W.a₁ * fi * v₂ + pC W.a₂ * fi ^ 2 * v₂ +
          pC W.a₃ * v₂ ^ 2 + pC W.a₄ * fi * v₂ ^ 2 +
          pC W.a₆ * v₂ ^ 3 →
        v₁ = v₂ := by
      intro v₁ v₂ h10 h20 he1 he2
      have hfactor : ∃ q : PowerSeries K, pCC q = 0 ∧
          v₁ - v₂ = (v₁ - v₂) * q := by
        refine ⟨pC W.a₁ * fi + pC W.a₂ * fi ^ 2 +
          pC W.a₃ * (v₁ + v₂) + pC W.a₄ * fi * (v₁ + v₂) +
          pC W.a₆ * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2), ?_, ?_⟩
        · simp [hfi0, h10, h20]
        · linear_combination he1 - he2
      obtain ⟨q, hq0, hqeq⟩ := hfactor
      have h1q : (v₁ - v₂) * (1 - q) = 0 := by linear_combination hqeq
      have := congr_arg (· * gInv q) h1q
      rw [mul_assoc, geomInvOneSub_mul hq0, mul_one, zero_mul] at this
      exact sub_eq_zero.mp this
    refine hdiff _ _ (cc_sub0 hfi0 (cc_wW W))
      (by simp [cc_wW]) (sub_wW_eq W hfi0) ?_
    have hw := weierstrassW_eq W
    have hD_def : D = 1 - (pC W.a₁ * z + pC W.a₃ * w) := rfl
    have hkey : (-w * g) * D ^ 3 = (fi ^ 3 + pC W.a₁ * fi * (-w * g) +
        pC W.a₂ * fi ^ 2 * (-w * g) + pC W.a₃ * (-w * g) ^ 2 +
        pC W.a₄ * fi * (-w * g) ^ 2 + pC W.a₆ * (-w * g) ^ 3) * D ^ 3 := by
      calc (-w * g) * D ^ 3 = -w * (D * g) * D ^ 2 := by ring
        _ = -w * D ^ 2 := by rw [hDg, mul_one]
        _ = -w * (1 - pC W.a₁ * z - pC W.a₃ * w) ^ 2 := by
            rw [hD_def]; ring
        _ = -(z ^ 3 + pC W.a₂ * z ^ 2 * w + pC W.a₄ * z * w ^ 2 +
              pC W.a₆ * w ^ 3) +
            (pC W.a₁ * z + pC W.a₃ * w) * w *
              (1 - pC W.a₁ * z - pC W.a₃ * w) := by
            linear_combination -hw
        _ = (-z) ^ 3 * (D * g) ^ 3 +
            pC W.a₁ * (-z) * (-w) * (D * g) ^ 2 * D +
            pC W.a₂ * (-z) ^ 2 * (-w) * (D * g) ^ 3 +
            pC W.a₃ * (-w) ^ 2 * (D * g) ^ 2 * D +
            pC W.a₄ * (-z) * (-w) ^ 2 * (D * g) ^ 3 +
            pC W.a₆ * (-w) ^ 3 * (D * g) ^ 3 := by
            rw [hDg, hD_def]; ring
        _ = _ := by rw [hfi_eq]; ring
    have hmul := congr_arg (· * g ^ 3) hkey
    have hD3 : D ^ 3 * g ^ 3 = 1 := by rw [← mul_pow, hDg, one_pow]
    simpa only [mul_assoc, hD3, mul_one] using hmul
  have hwu' : pSb (pSb u (fInv W)) (wW W) =
      -wu * dinv := by
    rw [← PowerSeries.subst_comp_subst_apply (hasSubst_of_cc (cc_fInv W))
      (hasSubst_of_cc hu0), hw_inv, subst_map_mul hu0, subst_map_neg hu0]
  let L := FractionRing (MvPowerSeries σ K)
  let ι := algebraMap (MvPowerSeries σ K) L
  have hinj := frInj (MvPowerSeries σ K) L
  have hwu_ne : ι wu ≠ 0 := mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hu0 hu W)
  have hdinv_ι : ι dinv ≠ 0 := mt (fun h => hinj (h.trans (map_zero _).symm)) hdinv_ne
  have hd_ι : ι d * ι dinv = 1 := by rw [← map_mul, hd_mul, map_one]
  have hd_ne : ι d ≠ 0 := fun hc => by rw [hc, zero_mul] at hd_ι; exact zero_ne_one hd_ι
  simp only [fPt, Point.neg_some,
    Point.some.injEq, Affine.negY,
    WeierstrassCurve.toAffine]
  have hC : ∀ c : K, ι (mC c) = algebraMap K L c := fun _ => rfl
  refine ⟨?_, ?_⟩
  · change ι u / ι wu =
      ι (pSb u (fInv W)) /
        ι (pSb (pSb u (fInv W)) (wW W))
    rw [hwu', hu'eq, map_mul, map_mul, map_neg, map_neg,
      mul_div_mul_right _ _ hdinv_ι, neg_div_neg_eq]
  · change -(-1 / ι wu) - algebraMap K L W.a₁ * (ι u / ι wu) - algebraMap K L W.a₃ =
      -1 / ι (pSb (pSb u (fInv W)) (wW W))
    rw [hwu', map_mul, map_neg]
    have hd_exp : ι d = 1 - (algebraMap K L W.a₁ * ι u + algebraMap K L W.a₃ * ι wu) := by
      change ι (1 - (mC W.a₁ * u + mC W.a₃ * wu)) = _
      simp only [map_sub, map_one, map_add, map_mul, hC]
    have hmul_eq : -1 / (-(ι wu) * ι dinv) = ι d / ι wu := by
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hwu_ne) hdinv_ι)
      rw [mul_div_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr hwu_ne) hdinv_ι)]
      calc (-1 : L) = -(ι d * ι dinv) := by rw [hd_ι]
        _ = -(ι dinv) * (ι wu * (ι d / ι wu)) := by rw [mul_div_cancel₀ _ hwu_ne]; ring
        _ = (-(ι wu) * ι dinv) * (ι d / ι wu) := by ring
    rw [hmul_eq, hd_exp]
    apply mul_left_cancel₀ hwu_ne
    rw [mul_div_cancel₀ _ hwu_ne]
    calc ι wu * (-(-1 / ι wu) - algebraMap K L W.a₁ * (ι u / ι wu) - algebraMap K L W.a₃)
        = -(ι wu * (-1 / ι wu)) - algebraMap K L W.a₁ * (ι wu * (ι u / ι wu)) -
          algebraMap K L W.a₃ * ι wu := by ring
      _ = 1 - (algebraMap K L W.a₁ * ι u + algebraMap K L W.a₃ * ι wu) := by
          rw [mul_div_cancel₀ _ hwu_ne, mul_div_cancel₀ _ hwu_ne]; ring

private lemma formalPt_vieta_ring {A : Type*} [CommRing A]
    (a₁ a₂ a₃ a₄ a₆ lam nu z₁ z₂ z₃ w₁ w₂ w₃ d1 num c₁ c₀ : A)
    (hl1 : w₁ = lam * z₁ + nu) (hl2 : w₂ = lam * z₂ + nu) (hl3 : w₃ = lam * z₃ + nu)
    (hsum : d1 * (z₁ + z₂ + z₃) = -num)
    (hsym2 : d1 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) = c₁)
    (hprod : d1 * (z₁ * z₂ * z₃) = -c₀)
    (hd1 : d1 = 1 + a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3)
    (hnum : num = a₁ * lam + a₃ * lam ^ 2 + a₂ * nu + 2 * a₄ * lam * nu + 3 * a₆ * lam ^ 2 * nu)
    (hc1 : c₁ = a₁ * nu + 2 * a₃ * lam * nu + a₄ * nu ^ 2 + 3 * a₆ * lam * nu ^ 2 - lam)
    (hc0 : c₀ = -nu + a₃ * nu ^ 2 + a₆ * nu ^ 3) :
    d1 * (w₁ * w₂ * w₃) = nu ^ 3 ∧
      d1 * (z₁ * w₂ * w₃ + z₂ * w₁ * w₃ + z₃ * w₁ * w₂) =
        nu * (lam ^ 2 + a₁ * lam * nu - a₂ * nu ^ 2) := by
  constructor
  · have h : d1 * (w₁ * w₂ * w₃) =
        -lam ^ 3 * c₀ + lam ^ 2 * nu * c₁ - lam * nu ^ 2 * num + d1 * nu ^ 3 := by
      rw [hl1, hl2, hl3]
      linear_combination lam ^ 3 * hprod + lam ^ 2 * nu * hsym2 + lam * nu ^ 2 * hsum
    rw [h, hc0, hc1, hnum, hd1]; ring
  · have h : d1 * (z₁ * w₂ * w₃ + z₂ * w₁ * w₃ + z₃ * w₁ * w₂) =
        -3 * lam ^ 2 * c₀ + 2 * lam * nu * c₁ - nu ^ 2 * num := by
      rw [hl1, hl2, hl3]
      linear_combination 3 * lam ^ 2 * hprod + 2 * lam * nu * hsym2 + nu ^ 2 * hsum
    rw [h, hc0, hc1, hnum]; ring

private lemma formalPt_add_finish {K : Type*} [Field K] (W : WeierstrassCurve K)
    {L : Type*} [Field L] [Algebra K L]
    (x₁ x₂ x₃ y₁ y₃ lam nu w₁ w₂ w₃ d : L)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (hnu : nu ≠ 0) (hd : d ≠ 0)
    (hy₁ : y₁ = -1 / w₁) (hy₃ : y₃ = -1 / w₃)
    (hl1 : w₁ = lam * (x₁ * w₁) + nu) (hl3 : w₃ = lam * (x₃ * w₃) + nu)
    (hWp : d * (w₁ * w₂ * w₃) = nu ^ 3)
    (hZs : d * ((x₁ * w₁) * w₂ * w₃ + (x₂ * w₂) * w₁ * w₃ + (x₃ * w₃) * w₁ * w₂) =
      nu * (lam ^ 2 + algebraMap K L W.a₁ * lam * nu - algebraMap K L W.a₂ * nu ^ 2)) :
    (W.toAffine.baseChange L).addX x₁ x₂ (lam / nu) = x₃ ∧
      (W.toAffine.baseChange L).negAddY x₁ x₂ y₁ (lam / nu) = y₃ := by
  have haddX : (W.toAffine.baseChange L).addX x₁ x₂ (lam / nu) = x₃ := by
    simp only [Affine.addX, WeierstrassCurve.toAffine]
    have ha1 : (W.baseChange L).a₁ = algebraMap K L W.a₁ := rfl
    have ha2 : (W.baseChange L).a₂ = algebraMap K L W.a₂ := rfl
    rw [ha1, ha2, div_pow]
    have hnu2 : nu ^ 2 ≠ 0 := pow_ne_zero 2 hnu
    have hw123 : w₁ * w₂ * w₃ ≠ 0 := mul_ne_zero (mul_ne_zero hw₁ hw₂) hw₃
    apply mul_left_cancel₀ hd
    apply mul_right_cancel₀ (mul_ne_zero hnu2 hw123)
    have t1 : lam ^ 2 / nu ^ 2 * nu ^ 2 = lam ^ 2 := div_mul_cancel₀ _ hnu2
    have t2 : lam / nu * nu ^ 2 = lam * nu := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hnu]
    linear_combination (w₁ * w₂ * w₃) * d * t1 +
      algebraMap K L W.a₁ * (w₁ * w₂ * w₃) * d * t2 +
      (lam ^ 2 + algebraMap K L W.a₁ * lam * nu - algebraMap K L W.a₂ * nu ^ 2) * hWp -
      nu ^ 2 * hZs
  refine ⟨haddX, ?_⟩
  simp only [Affine.negAddY, haddX, hy₁, hy₃]
  apply mul_right_cancel₀ (mul_ne_zero hnu (mul_ne_zero hw₁ hw₃))
  have t1 : lam / nu * nu = lam := div_mul_cancel₀ _ hnu
  have t4 : -1 / w₁ * w₁ = -1 := div_mul_cancel₀ _ hw₁
  have t5 : -1 / w₃ * w₃ = -1 := div_mul_cancel₀ _ hw₃
  linear_combination (x₃ * w₃ * w₁ - x₁ * w₁ * w₃) * t1 + nu * w₃ * t4 - nu * w₁ * t5 +
    w₃ * hl1 - w₁ * hl3

private lemma formalLambda_nu_ne_zero {K : Type*} [Field K] (W : WeierstrassCurve K) :
    pSb (mX (R := K) (0 : Fin 2)) (wW W) -
      fLam W * mX 0 ≠ 0 := fun hnu0 => by
  let e : Fin 2 →₀ ℕ := fSg 0 2 + fSg 1 1
  have hz₁0 : mCC (mX (R := K) (0 : Fin 2)) = 0 := by simp
  have hw1e : mCf e
      (pSb (mX (R := K) (0 : Fin 2)) (wW W)) = 0 := by
    rw [coeff_subst_eq_sum hz₁0]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
    intro hk; have := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hk; simp [e] at this
  have hlame : mCf e (fLam W * mX 0) = 1 := by
    rw [mul_comm, MvPowerSeries.coeff_mul,
      Finset.sum_eq_single (fSg 0 1, fSg 0 1 + fSg 1 1)]
    · dsimp only
      rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul]
      change pCf
        (((fSg (0 : Fin 2) 1 + fSg 1 1 : Fin 2 →₀ ℕ) 0) +
          ((fSg (0 : Fin 2) 1 + fSg 1 1 : Fin 2 →₀ ℕ) 1) + 1)
        (wW W) = 1
      simp [coeff_three_weierstrassW W]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso; apply hne
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        refine Prod.ext h1 ?_; ext i
        have := congr_arg (fun d : Fin 2 →₀ ℕ => d i) hs
        fin_cases i <;> simp [e, h1] at this ⊢ <;> omega
      · exact zero_mul _
    · intro hn; exfalso; apply hn
      rw [memAD]
      change fSg (0 : Fin 2) 1 + (fSg 0 1 + fSg 1 1) =
        fSg 0 2 + fSg 1 1
      ext i; fin_cases i <;> simp
  have hc : mCf e
      (pSb (mX (R := K) (0 : Fin 2)) (wW W) -
        fLam W * mX 0) = -1 := by
    rw [map_sub, hw1e, hlame, zero_sub]
  rw [hnu0, map_zero] at hc
  exact one_ne_zero (neg_eq_zero.mp hc.symm)

private lemma weierstrassW_mv_unique {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) {z w : MvPowerSeries σ K}
    (hz0 : mCC z = 0) (hw0 : mCC w = 0)
    (hfix : w = z ^ 3 + mC W.a₁ * z * w + mC W.a₂ * z ^ 2 * w +
      mC W.a₃ * w ^ 2 + mC W.a₄ * z * w ^ 2 +
      mC W.a₆ * w ^ 3) :
    w = pSb z (wW W) := by
  let w' : MvPowerSeries σ K := pSb z (wW W)
  have hw'0 : mCC w' = 0 :=
    cc_sub0 hz0 (cc_wW W)
  have hfix' : w' = z ^ 3 + mC W.a₁ * z * w' + mC W.a₂ * z ^ 2 * w' +
      mC W.a₃ * w' ^ 2 + mC W.a₄ * z * w' ^ 2 +
      mC W.a₆ * w' ^ 3 := sub_wW_eq W hz0
  let q : MvPowerSeries σ K := mC W.a₁ * z + mC W.a₂ * z ^ 2 +
    mC W.a₃ * (w + w') + mC W.a₄ * z * (w + w') +
    mC W.a₆ * (w ^ 2 + w * w' + w' ^ 2)
  have hq0 : mCC q = 0 := by
    simp only [q, map_add, map_mul, sq, hz0, hw0, hw'0, mul_zero, add_zero]
  have h1q : (w - w') * (1 - q) = 0 := by dsimp only [q]; linear_combination hfix - hfix'
  let qinv : MvPowerSeries σ K := pSb q (gInv (pX : PowerSeries K))
  have hcan : (1 - q) * qinv = 1 := by
    have h := congr_arg (pSb q)
      (geomInvOneSub_mul (u := (pX : PowerSeries K)) (by simp))
    rwa [subst_map_mul hq0, subst_map_sub hq0, subst_map_one hq0,
      PowerSeries.subst_X (hasSubst_of_cc hq0)] at h
  have h2 := congr_arg (· * qinv) h1q
  rw [mul_assoc, hcan, mul_one, zero_mul] at h2
  exact sub_eq_zero.mp h2

private lemma formalPt_cubic_root {R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ a₆ lam nu den num c₁ c₀ u wu : R)
    (hden : den = a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3)
    (hnum : num = a₁ * lam + a₃ * lam ^ 2 + a₂ * nu + 2 * a₄ * lam * nu + 3 * a₆ * lam ^ 2 * nu)
    (hc1 : c₁ = a₁ * nu + 2 * a₃ * lam * nu + a₄ * nu ^ 2 + 3 * a₆ * lam * nu ^ 2 - lam)
    (hc0 : c₀ = a₃ * nu ^ 2 + a₆ * nu ^ 3 - nu)
    (hlin : wu = lam * u + nu) :
    (1 + den) * u ^ 3 + num * u ^ 2 + c₁ * u + c₀ =
      u ^ 3 + a₁ * u * wu + a₂ * u ^ 2 * wu + a₃ * wu ^ 2 + a₄ * u * wu ^ 2 + a₆ * wu ^ 3 - wu := by
  rw [hden, hnum, hc1, hc0, hlin]; ring

private lemma formalPt_slope_eq {K : Type*} [Field K] (W : WeierstrassCurve K)
    {L : Type*} [Field L] [Algebra K L] {dec : DecidableEq L}
    (z₁ z₂ w₁ w₂ lam nu : L)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hnu : nu ≠ 0) (hx : z₁ / w₁ ≠ z₂ / w₂)
    (hl1 : w₁ = lam * z₁ + nu) (hl2 : w₂ = lam * z₂ + nu) :
    @Affine.slope L _ (W.toAffine.baseChange L) dec (z₁ / w₁) (z₂ / w₂) (-1 / w₁) (-1 / w₂) = lam / nu := by
  rw [@Affine.slope_of_X_ne L _ (W.toAffine.baseChange L) dec _ _ _ _ hx, div_eq_div_iff (sub_ne_zero.mpr hx) hnu]
  apply mul_right_cancel₀ (mul_ne_zero hw₁ hw₂)
  have a1 : z₁ / w₁ * w₁ = z₁ := div_mul_cancel₀ _ hw₁
  have a2 : z₂ / w₂ * w₂ = z₂ := div_mul_cancel₀ _ hw₂
  have b1 : -1 / w₁ * w₁ = -1 := div_mul_cancel₀ _ hw₁
  have b2 : -1 / w₂ * w₂ = -1 := div_mul_cancel₀ _ hw₂
  linear_combination nu * w₂ * b1 - nu * w₁ * b2 - lam * w₂ * a1 + lam * w₁ * a2 +
    (nu + lam * z₂) * hl1 - (nu + lam * z₁) * hl2

private lemma formalPt_vieta_of_roots {R : Type*} [CommRing R] [NoZeroDivisors R]
    (a₁ a₂ a₃ a₄ a₆ lam nu z₁ z₂ z₃ w₁ w₂ w₃ d num c₁ c₀ : R)
    (hz21 : z₂ - z₁ ≠ 0)
    (hw1 : w₁ = lam * z₁ + nu) (hw2 : w₂ = lam * z₂ + nu) (hw3 : w₃ = lam * z₃ + nu)
    (hr1 : d * z₁ ^ 3 + num * z₁ ^ 2 + c₁ * z₁ + c₀ = 0)
    (hr2 : d * z₂ ^ 3 + num * z₂ ^ 2 + c₁ * z₂ + c₀ = 0)
    (hs1 : d * (z₁ + z₂ + z₃) = -num)
    (hd : d = 1 + (a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3))
    (hnum : num = a₁ * lam + a₃ * lam ^ 2 + a₂ * nu + 2 * a₄ * lam * nu + 3 * a₆ * lam ^ 2 * nu)
    (hc1 : c₁ = a₁ * nu + 2 * a₃ * lam * nu + a₄ * nu ^ 2 + 3 * a₆ * lam * nu ^ 2 - lam)
    (hc0 : c₀ = a₃ * nu ^ 2 + a₆ * nu ^ 3 - nu) :
    (d * z₃ ^ 3 + num * z₃ ^ 2 + c₁ * z₃ + c₀ = 0) ∧
    d * (w₁ * w₂ * w₃) = nu ^ 3 ∧
    d * (z₁ * w₂ * w₃ + z₂ * w₁ * w₃ + z₃ * w₁ * w₂) =
      nu * (lam ^ 2 + a₁ * lam * nu - a₂ * nu ^ 2) := by
  have hc1_eq : c₁ = -(d * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2) + num * (z₂ + z₁)) :=
    eq_of_sub_eq_zero ((mul_eq_zero.mp (show (z₂ - z₁) *
      (c₁ - -(d * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2) + num * (z₂ + z₁))) = 0 by
        linear_combination hr2 - hr1)).resolve_left hz21)
  refine ⟨by
    have hsub : (d * z₃ ^ 3 + num * z₃ ^ 2 + c₁ * z₃ + c₀) -
        (d * z₁ ^ 3 + num * z₁ ^ 2 + c₁ * z₁ + c₀) = 0 := by
      rw [hc1_eq]; linear_combination (z₃ - z₁) * (z₃ - z₂) * hs1
    linear_combination hsub + hr1,
    formalPt_vieta_ring a₁ a₂ a₃ a₄ a₆ lam nu z₁ z₂ z₃ w₁ w₂ w₃ d num c₁ c₀
      hw1 hw2 hw3 hs1
      (by linear_combination -hc1_eq + (z₂ + z₁) * hs1)
      (by linear_combination hr1 - z₁ * hc1_eq + z₁ * z₂ * hs1)
      (by rw [hd]; ring) hnum hc1 (by rw [hc0]; ring)⟩

private lemma formalPt_add_pair_finish {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic)
    {z₁ z₂ z₃ : MvPowerSeries (Fin 2) K}
    (hz₁0 : mCC z₁ = 0) (hz₁ : z₁ ≠ 0)
    (hz₂0 : mCC z₂ = 0) (hz₂ : z₂ ≠ 0)
    (hz₃0 : mCC z₃ = 0) (hz₃_ne : z₃ ≠ 0)
    (lam nu den : MvPowerSeries (Fin 2) K)
    (h1den : algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) (1 + den) ≠ 0)
    (hl1 : pSb z₁ (wW W) = lam * z₁ + nu)
    (hl2 : pSb z₂ (wW W) = lam * z₂ + nu)
    (hl3 : lam * z₃ + nu = pSb z₃ (wW W))
    (hnu : algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) nu ≠ 0)
    (hx : algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) z₁ /
        algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) (pSb z₁ (wW W)) ≠
      algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) z₂ /
        algebraMap _ (FractionRing (MvPowerSeries (Fin 2) K)) (pSb z₂ (wW W)))
    (hv1 : (1 + den) * (pSb z₁ (wW W) *
        pSb z₂ (wW W) * (lam * z₃ + nu)) = nu ^ 3)
    (hv2 : (1 + den) * (z₁ * pSb z₂ (wW W) * (lam * z₃ + nu) +
        z₂ * pSb z₁ (wW W) * (lam * z₃ + nu) +
        z₃ * pSb z₁ (wW W) * pSb z₂ (wW W)) =
      nu * (lam ^ 2 + mC W.a₁ * lam * nu - mC W.a₂ * nu ^ 2)) :
    fPt W hW hz₁0 hz₁ + fPt W hW hz₂0 hz₂ = -fPt W hW hz₃0 hz₃_ne := by
  let R := MvPowerSeries (Fin 2) K
  let L := FractionRing R
  let ι := algebraMap R L
  have hinj := frInj R L
  have hC : ∀ c : K, ι (mC c) = algebraMap K L c := fun _ => rfl
  let w₁ : R := pSb z₁ (wW W)
  let w₂ : R := pSb z₂ (wW W)
  let w₃ : R := lam * z₃ + nu
  have hw₁_ne : ι w₁ ≠ 0 := mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₁0 hz₁ W)
  have hw₂_ne : ι w₂ ≠ 0 := mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₂0 hz₂ W)
  have hw₃_ne : ι w₃ ≠ 0 := by
    change ι (lam * z₃ + nu) ≠ 0; rw [hl3]
    exact mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₃0 hz₃_ne W)
  have el1 : ι w₁ = ι lam * ι z₁ + ι nu := by dsimp only [w₁]; rw [hl1, map_add, map_mul]
  have el2 : ι w₂ = ι lam * ι z₂ + ι nu := by dsimp only [w₂]; rw [hl2, map_add, map_mul]
  have el3 : ι w₃ = ι lam * ι z₃ + ι nu := by dsimp only [w₃]; rw [map_add, map_mul]
  have ev1 : ι (1 + den) * (ι w₁ * ι w₂ * ι w₃) = ι nu ^ 3 := by
    simpa only [w₁, w₂, w₃, map_mul, map_pow] using congr_arg ι hv1
  have ev2 : ι (1 + den) * (ι z₁ / ι w₁ * ι w₁ * ι w₂ * ι w₃ +
      ι z₂ / ι w₂ * ι w₂ * ι w₁ * ι w₃ + ι z₃ / ι w₃ * ι w₃ * ι w₁ * ι w₂) =
      ι nu * (ι lam ^ 2 + algebraMap K L W.a₁ * ι lam * ι nu - algebraMap K L W.a₂ * ι nu ^ 2) := by
    rw [div_mul_cancel₀ _ hw₁_ne, div_mul_cancel₀ _ hw₂_ne, div_mul_cancel₀ _ hw₃_ne]
    simpa only [w₁, w₂, w₃, map_mul, map_add, map_sub, map_pow, hC] using congr_arg ι hv2
  have hslope := formalPt_slope_eq (dec := inferInstance) W (ι z₁) (ι z₂) (ι w₁) (ι w₂) (ι lam) (ι nu)
    hw₁_ne hw₂_ne hnu hx el1 el2
  obtain ⟨haddX, hnegAddY⟩ := formalPt_add_finish W
    (ι z₁ / ι w₁) (ι z₂ / ι w₂) (ι z₃ / ι w₃) (-1 / ι w₁) (-1 / ι w₃)
    (ι lam) (ι nu) (ι w₁) (ι w₂) (ι w₃) (ι (1 + den))
    hw₁_ne hw₂_ne hw₃_ne hnu h1den rfl rfl
    (by rwa [div_mul_cancel₀ _ hw₁_ne]) (by rwa [div_mul_cancel₀ _ hw₃_ne]) ev1 ev2
  dsimp only [fPt]
  rw [Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq]
  dsimp only [w₃] at haddX hnegAddY
  exact ⟨by rw [hslope, haddX, ← hl3],
    by dsimp only [Affine.addY]; rw [hslope, hnegAddY, haddX, ← hl3]⟩

private lemma formalPt_add_pair {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) :
    let z₁ : MvPowerSeries (Fin 2) K := mX 0
    let z₂ : MvPowerSeries (Fin 2) K := mX 1
    have hz₁0 : mCC z₁ = 0 := by simp [z₁]
    have hz₂0 : mCC z₂ = 0 := by simp [z₂]
    have hz₁ : z₁ ≠ 0 := fun hc => (one_ne_zero (α := K))
      (by simpa [z₁, MvPowerSeries.coeff_X] using
        (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
    have hz₂ : z₂ ≠ 0 := fun hc => (one_ne_zero (α := K))
      (by simpa [z₂, MvPowerSeries.coeff_X] using
        (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
    have hF0 : mCC (FGL W) = 0 :=
      cc_fgl W
    have hF : FGL W ≠ 0 := fun hc => by
      have := cf_sg_fgl W 0; rw [hc, map_zero] at this; exact one_ne_zero this.symm
    fPt W hW hz₁0 hz₁ + fPt W hW hz₂0 hz₂ = fPt W hW hF0 hF := by
  intro z₁ z₂ hz₁0 hz₂0 hz₁ hz₂ hF0 hF
  let R := MvPowerSeries (Fin 2) K
  let L := FractionRing R
  let ι := algebraMap R L
  have hinj := frInj R L
  have hC : ∀ c : K, ι (mC c) = algebraMap K L c := fun _ => rfl
  let w₁ : R := pSb z₁ (wW W)
  let w₂ : R := pSb z₂ (wW W)
  let lam : R := fLam W
  let nu : R := w₁ - lam * z₁
  let num : R := mC W.a₁ * lam + mC W.a₃ * lam ^ 2 +
    mC W.a₂ * nu + mC (2 * W.a₄) * lam * nu +
    mC (3 * W.a₆) * lam ^ 2 * nu
  let den : R := mC W.a₂ * lam + mC W.a₄ * lam ^ 2 +
    mC W.a₆ * lam ^ 3
  let z₃ : R := -z₁ - z₂ - num * mgInv den
  have hden_mul : (1 + den) * mgInv den = 1 :=
    mvGeomInvOneAdd_mul (by
      have hl0 : mCC lam = 0 := cc_fLam W
      simp [den, hl0, sq, pow_three])
  have h1den_ne : ι (1 + den) ≠ 0 := mt (fun h => hinj (h.trans (map_zero _).symm)) fun hc => by
    rw [hc, zero_mul] at hden_mul; exact zero_ne_one hden_mul
  have hw₁_ne : ι w₁ ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₁0 hz₁ W)
  have hw₂_ne : ι w₂ ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₂0 hz₂ W)
  have hz₃0 : mCC z₃ = 0 := constantCoeff_formalZ3 W
  have hz₃_ne : z₃ ≠ 0 := fun hc => by
    have he : mCf (fSg (0 : Fin 2) 1)
        (pSb (0 : R) (fInv W)) = 0 := by
      rw [coeff_subst_eq_sum (map_zero _)]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k with
      | zero => simp [pCf0, cc_fInv]
      | succ n => rw [zero_pow (Nat.succ_ne_zero n), map_zero, mul_zero]
    have h1 : mCf (fSg (0 : Fin 2) 1)
        (pSb z₃ (fInv W)) = 1 := cf_sg_fgl W 0
    rw [hc, he] at h1; exact zero_ne_one h1
  have hlam_sub : lam * (z₂ - z₁) = w₂ - w₁ := formalLambda_mul_sub W
  have hw₂_lin : w₂ = lam * z₂ + nu := by simp only [nu]; linear_combination -hlam_sub
  have hw₁_lin : w₁ = lam * z₁ + nu := by simp [nu]
  let c₁ := mC W.a₁ * nu + mC (2 * W.a₃) * lam * nu +
    mC W.a₄ * nu ^ 2 + mC (3 * W.a₆) * lam * nu ^ 2 - lam
  let c₀ := mC W.a₃ * nu ^ 2 + mC W.a₆ * nu ^ 3 - nu
  have hnum_rw : num = mC W.a₁ * lam + mC W.a₃ * lam ^ 2 +
      mC W.a₂ * nu + 2 * mC W.a₄ * lam * nu +
      3 * mC W.a₆ * lam ^ 2 * nu := by
    dsimp only [num]; simp only [map_mul, map_ofNat]
  have hc1_rw : c₁ = mC W.a₁ * nu + 2 * mC W.a₃ * lam * nu +
      mC W.a₄ * nu ^ 2 + 3 * mC W.a₆ * lam * nu ^ 2 - lam := by
    dsimp only [c₁]; simp only [map_mul, map_ofNat]
  have hr1 : (1 + den) * z₁ ^ 3 + num * z₁ ^ 2 + c₁ * z₁ + c₀ = 0 := by
    rw [formalPt_cubic_root _ _ _ _ _ lam nu den num c₁ c₀ z₁ w₁ rfl hnum_rw hc1_rw rfl hw₁_lin,
      ← sub_wW_eq W hz₁0, sub_self]
  have hr2 : (1 + den) * z₂ ^ 3 + num * z₂ ^ 2 + c₁ * z₂ + c₀ = 0 := by
    rw [formalPt_cubic_root _ _ _ _ _ lam nu den num c₁ c₀ z₂ w₂ rfl hnum_rw hc1_rw rfl hw₂_lin,
      ← sub_wW_eq W hz₂0, sub_self]
  have hz3_sum : (1 + den) * (z₁ + z₂ + z₃) = -num := by
    calc (1 + den) * (z₁ + z₂ + (-z₁ - z₂ - num * mgInv den))
        = -num * ((1 + den) * mgInv den) := by ring
      _ = -num := by rw [hden_mul, mul_one]
  have hz21 : z₂ - z₁ ≠ 0 := fun hc => one_ne_zero (α := K) <| by
    have h := congr_arg (mCf (fSg (1 : Fin 2) 1)) hc
    rw [map_sub, map_zero] at h
    change mCf (fSg (1 : Fin 2) 1) (mX 1) -
      mCf (fSg (1 : Fin 2) 1) (mX 0) = 0 at h
    rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl,
      if_neg (fun e => by have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) e; simp at this),
      sub_zero] at h
    exact h
  obtain ⟨hr3, hv_wprod⟩ := formalPt_vieta_of_roots
    (mC W.a₁) (mC W.a₂) (mC W.a₃)
    (mC W.a₄) (mC W.a₆)
    lam nu z₁ z₂ z₃ w₁ w₂ (lam * z₃ + nu) (1 + den) num c₁ c₀
    hz21 hw₁_lin hw₂_lin rfl hr1 hr2 hz3_sum rfl hnum_rw hc1_rw rfl

  let w₃ : R := lam * z₃ + nu
  have hw₃_eq : w₃ = pSb z₃ (wW W) :=
    weierstrassW_mv_unique W hz₃0 (by
      simp [w₃, lam, nu, w₁, hz₁0, hz₃0, cc_fLam,
        cc_sub0 hz₁0 (cc_wW W)]) <| by
      have hid := formalPt_cubic_root (mC W.a₁) (mC W.a₂)
        (mC W.a₃) (mC W.a₄) (mC W.a₆)
        lam nu den num c₁ c₀ z₃ w₃ rfl hnum_rw hc1_rw rfl rfl
      linear_combination hid - hr3
  have hw₃_ne : ι w₃ ≠ 0 := by
    rw [hw₃_eq]; exact mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₃0 hz₃_ne W)
  have hnu_ne : ι nu ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (formalLambda_nu_ne_zero W)

  have hx_ne : ι z₁ / ι w₁ ≠ ι z₂ / ι w₂ := by
    intro hxe
    have hcr : ι z₁ * ι w₂ = ι z₂ * ι w₁ := (div_eq_div_iff hw₁_ne hw₂_ne).mp hxe
    have : ι (z₁ - z₂) * ι nu = 0 := by
      have hl1 : ι w₁ = ι lam * ι z₁ + ι nu := by simp [hw₁_lin]
      have hl2 : ι w₂ = ι lam * ι z₂ + ι nu := by simp [hw₂_lin]
      rw [map_sub]; linear_combination hcr - (ι z₁ * hl2 - ι z₂ * hl1)
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hz21 (by have h0 : z₁ - z₂ = 0 := hinj (h1.trans (map_zero _).symm); linear_combination -h0)
    · exact hnu_ne h2

  obtain ⟨hF0', hF', hneg3⟩ := formalPt_neg W hW hz₃0 hz₃_ne
  exact (formalPt_add_pair_finish W hW hz₁0 hz₁ hz₂0 hz₂ hz₃0 hz₃_ne lam nu den
    h1den_ne hw₁_lin hw₂_lin hw₃_eq hnu_ne hx_ne hv_wprod.1 hv_wprod.2).trans hneg3

private noncomputable def liftSubstAlgHom {σ τ : Type*} [Fintype σ] [Fintype τ]
    {K : Type*} [Field K] {a : σ → MvPowerSeries τ K}
    (ha : ∀ i, mCC (a i) = 0)
    (hinj : Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha))) :
    FractionRing (MvPowerSeries σ K) →ₐ[K] FractionRing (MvPowerSeries τ K) :=
  let ψ := MvPowerSeries.substAlgHom (R := K) (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)
  let ιτ := algebraMap (MvPowerSeries τ K) (FractionRing (MvPowerSeries τ K))
  let φ : MvPowerSeries σ K →+* FractionRing (MvPowerSeries τ K) := ιτ.comp ψ.toRingHom
  have hφ : ∀ y : nonZeroDivisors (MvPowerSeries σ K), IsUnit (φ y) := fun y =>
    IsUnit.mk0 _ fun hc =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 <| hinj <|
        (frInj (MvPowerSeries τ K) _) (hc.trans (map_zero φ).symm)
  { IsLocalization.lift hφ with
    commutes' := fun c => by
      change IsLocalization.lift hφ (algebraMap (MvPowerSeries σ K) _ (mC c)) =
        algebraMap (MvPowerSeries τ K) _ (mC c)
      rw [IsLocalization.lift_eq]
      exact congr_arg ιτ (ψ.commutes c) }

private lemma liftSubstAlgHom_coe {σ τ : Type*} [Fintype σ] [Fintype τ]
    {K : Type*} [Field K] {a : σ → MvPowerSeries τ K}
    (ha : ∀ i, mCC (a i) = 0)
    (hinj : Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)))
    (f : MvPowerSeries σ K) :
    liftSubstAlgHom ha hinj (algebraMap (MvPowerSeries σ K) _ f) =
      algebraMap (MvPowerSeries τ K) _ (mSb a f) := by
  change IsLocalization.lift _ (algebraMap (MvPowerSeries σ K) _ f) = _
  rw [IsLocalization.lift_eq]; simp [MvPowerSeries.coe_substAlgHom]

private lemma liftSubstAlgHom_formalPt {σ τ : Type*} [Fintype σ] [Fintype τ]
    {K : Type*} [Field K] (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {a : σ → MvPowerSeries τ K} (ha : ∀ i, mCC (a i) = 0)
    (hinj : Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)))
    {u : MvPowerSeries σ K} (hu0 : mCC u = 0) (hu : u ≠ 0) :
    let u' := mSb a u
    have hu'0 : mCC u' = 0 := by
      rw [MvPowerSeries.constantCoeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)]
      refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
      by_cases hd : d = 0
      · subst hd; simp [mCf0, hu0]
      · obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
          by_contra hc; push Not at hc; exact hd (Finsupp.ext hc)
        have hp0 : mCC (d.prod fun t e => a t ^ e) = 0 := by
          rw [Finsupp.prod, map_prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs)
            (by rw [map_pow, ha s, zero_pow hs])
        rw [hp0, smul_zero]
    have hu' : u' ≠ 0 := fun hc => hu (hinj (by
      rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hc))
    Point.map (R := K) (S := K) (liftSubstAlgHom ha hinj)
      (fPt W hW hu0 hu) = fPt W hW hu'0 hu' := by
  intro u' hu'0 hu'
  have hwu : mSb a (pSb u (wW W)) =
      pSb u' (wW W) := by
    exact MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc hu0))
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (wW W)
  simp only [fPt, Point.map_some,
    Point.some.injEq, map_div₀, map_neg, map_one,
    liftSubstAlgHom_coe ha hinj]
  exact ⟨by rw [hwu], by rw [hwu]⟩

private lemma formalPt_add_of_indep {τ : Type*} [Fintype τ] {K : Type*} [Field K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {u₀ u₁ : MvPowerSeries τ K}
    (h₀ : mCC u₀ = 0) (h₁ : mCC u₁ = 0)
    (hinj : Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (mhs_pair h₀ h₁))) :
    have hu₀ : u₀ ≠ 0 := fun hc => by
      have : (mX 0 : MvPowerSeries (Fin 2) K) = 0 := hinj (by
        rw [map_zero, MvPowerSeries.coe_substAlgHom,
          MvPowerSeries.subst_X (mhs_pair h₀ h₁)]; exact hc)
      have := congr_arg (mCf (fSg (0 : Fin 2) 1)) this
      simp [MvPowerSeries.coeff_X] at this
    have hu₁ : u₁ ≠ 0 := fun hc => by
      have : (mX 1 : MvPowerSeries (Fin 2) K) = 0 := hinj (by
        rw [map_zero, MvPowerSeries.coe_substAlgHom,
          MvPowerSeries.subst_X (mhs_pair h₀ h₁)]; exact hc)
      have := congr_arg (mCf (fSg (1 : Fin 2) 1)) this
      simp [MvPowerSeries.coeff_X] at this
    let uF := mSb ![u₀, u₁] (FGL W)
    have huF0 : mCC uF = 0 :=
      cc_msub0 h₀ h₁ (cc_fgl W)
    have huF : uF ≠ 0 := fun hc => by
      have hFne : FGL W ≠ 0 := fun h0 => (one_ne_zero (α := K))
        (by simpa [h0] using (cf_sg_fgl W 0).symm)
      exact hFne (hinj (by rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hc))
    fPt W hW h₀ hu₀ + fPt W hW h₁ hu₁ = fPt W hW huF0 huF := by
  intro hu₀ hu₁ uF huF0 huF
  have ha : ∀ i : Fin 2, mCC (![u₀, u₁] i) = 0 := fun i => by
    fin_cases i <;> simpa
  have hpair := congr_arg
    (Point.map (R := K) (S := K) (liftSubstAlgHom ha hinj))
    (formalPt_add_pair W hW)
  rw [map_add, liftSubstAlgHom_formalPt W hW ha hinj,
    liftSubstAlgHom_formalPt W hW ha hinj, liftSubstAlgHom_formalPt W hW ha hinj] at hpair
  have hX0 : mSb ![u₀, u₁] (mX (R := K) 0) = u₀ :=
    MvPowerSeries.subst_X (mhs_pair h₀ h₁) 0
  have hX1 : mSb ![u₀, u₁] (mX (R := K) 1) = u₁ :=
    MvPowerSeries.subst_X (mhs_pair h₀ h₁) 1
  have hcongr : ∀ {v₁ v₂ : MvPowerSeries τ K} (hv10 : mCC v₁ = 0)
      (hv1 : v₁ ≠ 0) (hv20 : mCC v₂ = 0) (hv2 : v₂ ≠ 0),
      v₁ = v₂ → fPt W hW hv10 hv1 = fPt W hW hv20 hv2 := by
    rintro v _ hv10 hv1 _ _ rfl; rfl
  rw [hcongr _ _ h₀ hu₀ hX0, hcongr _ _ h₁ hu₁ hX1] at hpair
  exact hpair

private lemma subst_pair_inj_of_equiv {τ : Type*} [Fintype τ] {K : Type*} [Field K]
    {u₀ u₁ : MvPowerSeries τ K}
    (h₀ : mCC u₀ = 0) (h₁ : mCC u₁ = 0)
    (b : τ → MvPowerSeries (Fin 2) K)
    (hb : ∀ j, mCC (b j) = 0)
    (hb₀ : mSb b u₀ = mX 0)
    (hb₁ : mSb b u₁ = mX 1) :
    Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair h₀ h₁)) := by
  have hleft : ∀ f : MvPowerSeries (Fin 2) K,
      mSb b (mSb ![u₀, u₁] f) = f := fun f => by
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair h₀ h₁)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hb)]
    have hcomp : (fun s => mSb b (![u₀, u₁] s)) = mX := by
      ext i; fin_cases i <;> simp [hb₀, hb₁]
    rw [hcomp, MvPowerSeries.subst_self]; rfl
  intro f g hfg
  have hcoe := MvPowerSeries.coe_substAlgHom (R := K) (mhs_pair h₀ h₁)
  have hfg' : mSb ![u₀, u₁] f = mSb ![u₀, u₁] g :=
    (congr_fun hcoe f).symm.trans (hfg.trans (congr_fun hcoe g))
  exact (hleft f).symm.trans ((congr_arg (mSb b) hfg').trans (hleft g))

private lemma fgl_comm {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) :
    mSb ![mX (R := K) 1, mX 0] (FGL W) =
      FGL W := by
  have h0 : mCC (mX (R := K) (0 : Fin 2)) = 0 := by simp
  have h1 : mCC (mX (R := K) (1 : Fin 2)) = 0 := by simp
  have hinj := subst_pair_inj_of_equiv h1 h0 ![mX 1, mX 0]
    (fun j => by fin_cases j <;> simp)
    (MvPowerSeries.subst_X (mhs_pair h1 h0) 1)
    (MvPowerSeries.subst_X (mhs_pair h1 h0) 0)
  have hadd1 := formalPt_add_of_indep W hW h1 h0 hinj
  have hadd2 := formalPt_add_pair W hW
  exact formalPt_eq_of_x_div_y W hW _ _ _ _ (hadd1.symm.trans ((add_comm _ _).trans hadd2))

private lemma fgl_sub_r0 {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hinv_cancel : pSb (fInv W) (fInv W) = pX) :
    mSb ![pX, (0 : PowerSeries K)] (FGL W) =
      pX := by
  let z : PowerSeries K := pX
  let w : PowerSeries K := wW W
  have hlam0 : mSb ![z, (0 : PowerSeries K)] (fLam W) =
      PowerSeries.mk fun n => pCf (n + 1) w := by
    ext n
    change mCf (fSg () n) _ = _
    rw [coeff_mvSubst_pair_eq_sum (show pCC z = 0 by simp [z]) (show pCC (0 : PowerSeries K) = 0 by simp)]
    have hsum : ((fSg () n : Unit →₀ ℕ).sum fun _ m => m) = n := by simp
    rw [hsum, Finset.sum_eq_single (n, 0)]
    · simp only [Finsupp.single_zero, add_zero, pow_zero, mul_one]
      have hflc : mCf (fSg (0 : Fin 2) n) (fLam W) =
          pCf (n + 1) w := by
        change pCf ((fSg (0 : Fin 2) n) 0 +
          (fSg (0 : Fin 2) n) 1 + 1) w = _
        simp
      rw [hflc]
      change pCf (n + 1) w * pCf n (z ^ n) = _
      rw [PowerSeries.coeff_X_pow_self, mul_one, PowerSeries.coeff_mk]
    · intro p _ hne
      by_cases hp2 : p.2 = 0
      · have hp1 : p.1 ≠ n := fun hc => hne (Prod.ext hc hp2)
        simp only [hp2, pow_zero, mul_one]
        change _ * pCf n (z ^ p.1) = 0
        rw [PowerSeries.coeff_X_pow, if_neg hp1.symm, mul_zero]
      · rw [zero_pow hp2, mul_zero, map_zero, mul_zero]
    · simp
  let v : PowerSeries K := PowerSeries.mk fun n => pCf (n + 1) w
  have hvz : v * z = w := by
    ext n; rw [mul_comm]
    cases n with
    | zero => simp [z, pCf0, w, cc_wW]
    | succ m => change pCf (m + 1) (pX * v) = pCf (m + 1) w; rw [pCfSX, PowerSeries.coeff_mk]
  have hv0 : pCC v = 0 := by
    rw [← pCf0, PowerSeries.coeff_mk]
    exact cf_wW_lt3 W (show 1 < 3 by omega)
  have hhs := mhs_pair (show pCC z = 0 by simp [z])
    (show pCC (0 : PowerSeries K) = 0 by simp)
  have hw1s : mSb ![z, (0 : PowerSeries K)]
      (pSb (mX (R := K) (0 : Fin 2)) w) = w := by
    change mSb ![z, (0 : PowerSeries K)]
      (mSb (fun _ : Unit => mX (R := K) (0 : Fin 2)) w) = w
    rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc (by simp))) hhs]
    have : (mSb ![z, (0 : PowerSeries K)] ∘ fun _ : Unit =>
        mX (R := K) (0 : Fin 2)) = fun _ => z := by
      exact funext fun _ => MvPowerSeries.subst_X hhs 0
    change mSb (mSb ![z, 0] ∘ _) w = w
    rw [this]; exact PowerSeries.X_subst w
  have hnus : mSb ![z, (0 : PowerSeries K)]
      (pSb (mX (R := K) (0 : Fin 2)) w -
        fLam W * mX 0) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom (R := K) hhs, map_sub, map_mul]
    simp only [MvPowerSeries.coe_substAlgHom, hw1s, hlam0, MvPowerSeries.subst_X hhs 0]
    exact sub_eq_zero.mpr hvz.symm
  have hz3s : mSb ![z, (0 : PowerSeries K)]
      (-(mX 0) - mX 1 -
        (mC W.a₁ * fLam W + mC W.a₃ * fLam W ^ 2 +
          mC W.a₂ * (pSb (mX 0) w -
            fLam W * mX 0) +
          mC (2 * W.a₄) * fLam W *
            (pSb (mX 0) w - fLam W * mX 0) +
          mC (3 * W.a₆) * fLam W ^ 2 *
            (pSb (mX 0) w - fLam W * mX 0)) *
        mgInv (mC W.a₂ * fLam W +
          mC W.a₄ * fLam W ^ 2 +
          mC W.a₆ * fLam W ^ 3)) = fInv W := by
    let den1 : PowerSeries K := pC W.a₂ * v + pC W.a₄ * v ^ 2 +
      pC W.a₆ * v ^ 3
    let ginv := mSb ![z, (0 : PowerSeries K)]
      (mgInv (mC W.a₂ * fLam W +
        mC W.a₄ * fLam W ^ 2 +
        mC W.a₆ * fLam W ^ 3))
    have hden_inv : (1 + den1) * ginv = 1 := by
      have hm := congr_arg (MvPowerSeries.substAlgHom (R := K) hhs)
        (mvGeomInvOneAdd_mul (u := mC W.a₂ * fLam W +
          mC W.a₄ * fLam W ^ 2 +
          mC W.a₆ * fLam W ^ 3)
          (by simp [cc_fLam, sq]))
      simp only [map_mul, map_add, map_one, map_pow] at hm
      have hC : ∀ c : K, (MvPowerSeries.substAlgHom (R := K) hhs) (mC c) =
          pC c := fun c => (MvPowerSeries.substAlgHom (R := K) hhs).commutes c
      simp only [hC, MvPowerSeries.coe_substAlgHom, hlam0] at hm
      exact hm
    have h1 : mSb ![z, (0 : PowerSeries K)]
        (-(mX 0) - mX 1 -
          (mC W.a₁ * fLam W + mC W.a₃ * fLam W ^ 2 +
            mC W.a₂ * (pSb (mX 0) w -
              fLam W * mX 0) +
            mC (2 * W.a₄) * fLam W *
              (pSb (mX 0) w - fLam W * mX 0) +
            mC (3 * W.a₆) * fLam W ^ 2 *
              (pSb (mX 0) w - fLam W * mX 0)) *
          mgInv (mC W.a₂ * fLam W +
            mC W.a₄ * fLam W ^ 2 +
            mC W.a₆ * fLam W ^ 3)) =
        -z - (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ginv := by
      rw [← MvPowerSeries.coe_substAlgHom hhs]
      simp only [map_sub, map_neg, map_add, map_mul, map_pow]
      have hC : ∀ c : K, (MvPowerSeries.substAlgHom (R := K) hhs) (mC c) =
          pC c := fun c => (MvPowerSeries.substAlgHom (R := K) hhs).commutes c
      have hns : (MvPowerSeries.substAlgHom (R := K) hhs)
          (pSb (mX (R := K) (0 : Fin 2)) w -
            fLam W * mX 0) = 0 := by
        rwa [MvPowerSeries.coe_substAlgHom]
      rw [map_sub, map_mul] at hns
      have hnv : mSb ![z, (0 : PowerSeries K)]
          (pSb (mX (R := K) (0 : Fin 2)) w) - v * z = 0 := by
        simpa only [MvPowerSeries.coe_substAlgHom, hlam0, MvPowerSeries.subst_X hhs 0,
          Matrix.cons_val_zero] using hns
      simp only [hC, MvPowerSeries.coe_substAlgHom, hlam0,
        MvPowerSeries.subst_X hhs 0, MvPowerSeries.subst_X hhs 1,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hnv' : mSb ![z, (0 : PowerSeries K)]
          (pSb (mX (R := K) (0 : Fin 2)) w) -
          (PowerSeries.mk fun n => pCf (n + 1) w) * z = 0 := hnv
      rw [hnv']; simp only [mul_zero, add_zero]; rfl
    rw [h1]
    let u1 : PowerSeries K := pC W.a₁ * z + pC W.a₃ * w
    have hu10 : pCC u1 = 0 := by simp [u1, z, w, cc_wW]
    have hweq : z ^ 3 * (1 + den1) = w * (1 - u1) := by
      have hw := weierstrassW_eq W
      have hvw : w = v * z := hvz.symm
      dsimp only [den1, u1, z, w] at hw hvw ⊢
      linear_combination -hw -
        (pC W.a₂ * pX ^ 2 +
          pC W.a₄ * pX * (wW W + v * pX) +
          pC W.a₆ * (wW W ^ 2 + wW W * (v * pX) +
            (v * pX) ^ 2)) * hvw
    have hkey : (-z - (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ginv) *
        (1 + den1) * (1 - u1) * z ^ 2 = -z * (1 + den1) * z ^ 2 := by
      have hr1 : (-z - (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ginv) *
          (1 + den1) = -z * (1 + den1) -
          (pC W.a₁ * v + pC W.a₃ * v ^ 2) := by
        calc (-z - (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ginv) * (1 + den1)
            = -z * (1 + den1) -
              (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ((1 + den1) * ginv) := by
              ring
          _ = -z * (1 + den1) - (pC W.a₁ * v + pC W.a₃ * v ^ 2) := by
              rw [hden_inv, mul_one]
      rw [hr1]
      have hu1v : (pC W.a₁ * v + pC W.a₃ * v ^ 2) * z ^ 2 = u1 * w := by
        simp only [u1, ← hvz]; ring
      linear_combination u1 * hweq - (1 - u1) * hu1v
    have hz_ne : z ≠ 0 := PowerSeries.X_ne_zero
    have h1d_ne : 1 + den1 ≠ 0 := fun hc => by
      rw [hc, zero_mul] at hden_inv; exact zero_ne_one hden_inv
    have hstep := mul_right_cancel₀ (pow_ne_zero 2 hz_ne) hkey
    have hstep2 : (-z - (pC W.a₁ * v + pC W.a₃ * v ^ 2) * ginv) *
        (1 - u1) = -z := mul_right_cancel₀ h1d_ne (by linear_combination hstep)
    have := congr_arg (· * gInv u1) hstep2
    simpa only [mul_assoc, geomInvOneSub_mul hu10, mul_one, fInv, u1, z, w] using this
  change mSb ![z, (0 : PowerSeries K)]
    (mSb (fun _ : Unit => _) (fInv W)) = z
  rw [MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.const (hasSubst_of_cc (constantCoeff_formalZ3 W))) hhs]
  change pSb (mSb ![z, 0] _) (fInv W) = z
  rw [hz3s]; exact hinv_cancel

private lemma fgl_assoc {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) :
    let X₀ : MvPowerSeries (Fin 3) K := mX 0
    let X₁ : MvPowerSeries (Fin 3) K := mX 1
    let X₂ : MvPowerSeries (Fin 3) K := mX 2
    let F := FGL W
    mSb ![mSb ![X₀, X₁] F, X₂] F =
      mSb ![X₀, mSb ![X₁, X₂] F] F := by
  intro X₀ X₁ X₂ F
  have hX : ∀ i : Fin 3, mCC (mX (R := K) i) = 0 :=
    fun _ => by simp
  have hF0 := cc_fgl W
  have hinv_cancel : (pSb (fInv W) (fInv W) : PowerSeries K) =
      pX := by
    have hz : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
    have hz0 : pCC (pX : PowerSeries K) = 0 := by simp
    obtain ⟨h10, h1, hn1⟩ := formalPt_neg W hW hz0 hz
    obtain ⟨h20, h2, hn2⟩ := formalPt_neg W hW h10 h1
    have heq : fPt W hW h20 h2 = fPt W hW hz0 hz := by
      rw [← hn2, ← hn1, neg_neg]
    have := formalPt_eq_of_x_div_y W hW h20 h2 hz0 hz heq
    have hself : (pSb (pX : PowerSeries K) (fInv W) :
        PowerSeries K) = fInv W := PowerSeries.X_subst _
    simpa only [hself] using this
  have hF_right_zero : mSb ![pX, (0 : PowerSeries K)] F =
      pX := fgl_sub_r0 W hinv_cancel
  have hF_left_zero : mSb ![(0 : PowerSeries K), pX] F =
      pX := by
    have hhs := mhs_pair (show pCC (0 : PowerSeries K) = 0 by simp)
      (show pCC (pX : PowerSeries K) = 0 by simp)
    change mSb ![0, pX] (FGL W) = _
    conv_lhs => rw [← fgl_comm W hW]
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair (by simp) (by simp)) hhs]
    have : (fun s => mSb ![(0 : PowerSeries K), pX]
        (![mX (R := K) 1, mX 0] s)) = ![pX, 0] := by
      ext i; fin_cases i <;> simp [MvPowerSeries.subst_X hhs]
    rw [this, hF_right_zero]
  have hF_sub_zero : ∀ {τ : Type} [Fintype τ] (u : MvPowerSeries τ K),
      mCC u = 0 →
      mSb ![u, 0] F = u ∧ mSb ![0, u] F = u := by
    intro τ _ u hu0
    constructor
    · have h1 := congr_arg (pSb u) hF_right_zero
      rw [PowerSeries.subst_X (hasSubst_of_cc hu0)] at h1
      change mSb (fun _ : Unit => u)
        (mSb ![pX, (0 : PowerSeries K)] F) = u at h1
      rw [MvPowerSeries.subst_comp_subst_apply
        (mhs_pair (show pCC (pX : PowerSeries K) = 0 by simp)
          (show pCC (0 : PowerSeries K) = 0 by simp))
        (PowerSeries.HasSubst.const (hasSubst_of_cc hu0))] at h1
      convert h1 using 2; funext i; fin_cases i
      · exact (PowerSeries.subst_X (hasSubst_of_cc hu0)).symm
      · exact (by rw [← MvPowerSeries.coe_substAlgHom (R := K)
            (PowerSeries.HasSubst.const (hasSubst_of_cc hu0)), map_zero] :
            mSb (fun _ : Unit => u) (0 : PowerSeries K) = 0).symm
    · have h1 := congr_arg (pSb u) hF_left_zero
      rw [PowerSeries.subst_X (hasSubst_of_cc hu0)] at h1
      change mSb (fun _ : Unit => u)
        (mSb ![(0 : PowerSeries K), pX] F) = u at h1
      rw [MvPowerSeries.subst_comp_subst_apply
        (mhs_pair (show pCC (0 : PowerSeries K) = 0 by simp)
          (show pCC (pX : PowerSeries K) = 0 by simp))
        (PowerSeries.HasSubst.const (hasSubst_of_cc hu0))] at h1
      convert h1 using 2; funext i; fin_cases i
      · exact (by rw [← MvPowerSeries.coe_substAlgHom (R := K)
            (PowerSeries.HasSubst.const (hasSubst_of_cc hu0)), map_zero] :
            mSb (fun _ : Unit => u) (0 : PowerSeries K) = 0).symm
      · exact (PowerSeries.subst_X (hasSubst_of_cc hu0)).symm
  have h01 : mCC (mSb ![X₀, X₁] F) = 0 :=
    cc_msub0 (hX 0) (hX 1) hF0
  have h12 : mCC (mSb ![X₁, X₂] F) = 0 :=
    cc_msub0 (hX 1) (hX 2) hF0
  let b : Fin 3 → MvPowerSeries (Fin 2) K := ![mX 0, 0, mX 1]
  have hb : ∀ j : Fin 3, mCC (b j) = 0 := fun j => by
    fin_cases j <;> simp [b]
  have hhsb := MvPowerSeries.hasSubst_of_constantCoeff_zero hb
  have hinj01 : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair (hX 0) (hX 1))) :=
    subst_pair_inj_of_equiv (hX 0) (hX 1) ![mX 0, mX 1, 0]
      (fun j => by fin_cases j <;> simp)
      (MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun j : Fin 3 => by fin_cases j <;> simp)) 0)
      (MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun j : Fin 3 => by fin_cases j <;> simp)) 1)
  have hinj12 : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair (hX 1) (hX 2))) :=
    subst_pair_inj_of_equiv (hX 1) (hX 2) ![0, mX 0, mX 1]
      (fun j => by fin_cases j <;> simp)
      (MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun j : Fin 3 => by fin_cases j <;> simp)) 1)
      (MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun j : Fin 3 => by fin_cases j <;> simp)) 2)
  have hinjL : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair h01 (hX 2))) := by
    refine subst_pair_inj_of_equiv h01 (hX 2) b hb ?_ (MvPowerSeries.subst_X hhsb 2)
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair (hX 0) (hX 1)) hhsb]
    have : (fun s => mSb b (![X₀, X₁] s)) = ![mX 0, 0] := by
      ext i; fin_cases i <;> simp [X₀, X₁, b, MvPowerSeries.subst_X hhsb]
    rw [this]; exact (hF_sub_zero (mX (R := K) (0 : Fin 2)) (by simp)).1
  have hinjR : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair (hX 0) h12)) := by
    refine subst_pair_inj_of_equiv (hX 0) h12 b hb (MvPowerSeries.subst_X hhsb 0) ?_
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair (hX 1) (hX 2)) hhsb]
    have : (fun s => mSb b (![X₁, X₂] s)) = ![0, mX 1] := by
      ext i; fin_cases i <;> simp [X₁, X₂, b, MvPowerSeries.subst_X hhsb]
    rw [this]; exact (hF_sub_zero (mX (R := K) (1 : Fin 2)) (by simp)).2
  have e1 := formalPt_add_of_indep W hW (hX 0) (hX 1) hinj01
  have e2 := formalPt_add_of_indep W hW h01 (hX 2) hinjL
  have e3 := formalPt_add_of_indep W hW (hX 1) (hX 2) hinj12
  have e4 := formalPt_add_of_indep W hW (hX 0) h12 hinjR
  have heq := (e2.symm.trans (by rw [← e1, add_assoc, e3])).trans e4
  exact formalPt_eq_of_x_div_y W hW _ _ _ _ heq

private lemma fge_zero {K : Type*} [Field K] (W : WeierstrassCurve K)
    (_hW : W.IsElliptic) : IsFormalGroupEnd (FGL W) 0 := by
  have hF0 := cc_fgl W
  have hsub0 : ∀ {τ : Type} [Fintype τ] {a : MvPowerSeries τ K},
      mCC a = 0 → pSb a (0 : PowerSeries K) = 0 := by
    intro τ _ a ha
    rw [← PowerSeries.coe_substAlgHom (hasSubst_of_cc ha), map_zero]
  refine ⟨by simp, ?_⟩
  have zF : pSb (FGL W) (0 : PowerSeries K) = 0 := hsub0 hF0
  have z0 := hsub0 (show mCC (mX (R := K) (0 : Fin 2)) = 0 by simp)
  have z1 := hsub0 (show mCC (mX (R := K) (1 : Fin 2)) = 0 by simp)
  rw [zF, z0, z1]
  ext d
  rw [map_zero, coeff_mvSubst_pair_eq_sum (by simp) (by simp)]
  refine (Finset.sum_eq_zero fun p _ => ?_).symm
  by_cases h1 : p.1 = 0
  · by_cases h2 : p.2 = 0
    · simp [h1, h2, mCf0, hF0]
    · rw [zero_pow h2, mul_zero, map_zero, mul_zero]
  · rw [zero_pow h1, zero_mul, map_zero, mul_zero]

private lemma fge_id {K : Type*} [Field K] (W : WeierstrassCurve K) :
    IsFormalGroupEnd (FGL W) pX := by
  have hF0 := cc_fgl W
  refine ⟨by simp, ?_⟩
  rw [PowerSeries.subst_X (hasSubst_of_cc hF0),
    PowerSeries.subst_X (hasSubst_of_cc (by simp)),
    PowerSeries.subst_X (hasSubst_of_cc (by simp))]
  have hvec : (![mX (R := K) 0, mX 1] :
      Fin 2 → MvPowerSeries (Fin 2) K) = mX := by
    ext i; fin_cases i <;> rfl
  rw [hvec, MvPowerSeries.subst_self]; rfl

private lemma fge_fInv {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) : IsFormalGroupEnd (FGL W) (fInv W) := by
  have hfi0 := cc_fInv W
  refine ⟨hfi0, ?_⟩
  have h0 : mCC (mX (R := K) (0 : Fin 2)) = 0 := by simp
  have h1 : mCC (mX (R := K) (1 : Fin 2)) = 0 := by simp
  have hF0 := cc_fgl W
  obtain ⟨_, _, hn0⟩ := formalPt_neg W hW h0 (fun hc => (one_ne_zero (α := K))
    (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm))
  obtain ⟨_, _, hn1⟩ := formalPt_neg W hW h1 (fun hc => (one_ne_zero (α := K))
    (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm))
  obtain ⟨_, _, hnF⟩ := formalPt_neg W hW hF0 (fun hc => (one_ne_zero (α := K))
    (by simpa [hc] using (cf_sg_fgl W 0).symm))
  have hinv_inv : (pSb (fInv W) (fInv W) : PowerSeries K) =
      pX := by
    obtain ⟨h10, h1', g1⟩ := formalPt_neg W hW
      (show pCC (pX : PowerSeries K) = 0 by simp)
      (PowerSeries.X_ne_zero (R := K))
    obtain ⟨h20, h2', g2⟩ := formalPt_neg W hW h10 h1'
    have := formalPt_eq_of_x_div_y W hW h20 h2'
      (show pCC (pX : PowerSeries K) = 0 by simp)
      PowerSeries.X_ne_zero
      (by rw [← g2, ← g1, neg_neg])
    have hself : (pSb (pX : PowerSeries K) (fInv W) :
        PowerSeries K) = fInv W := PowerSeries.X_subst _
    simpa only [hself] using this
  let u₀ := pSb (mX (R := K) (0 : Fin 2)) (fInv W)
  let u₁ := pSb (mX (R := K) (1 : Fin 2)) (fInv W)
  have hu₀0 : mCC u₀ = 0 := cc_sub0 h0 hfi0
  have hu₁0 : mCC u₁ = 0 := cc_sub0 h1 hfi0
  have hinj : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair hu₀0 hu₁0)) := by
    refine subst_pair_inj_of_equiv hu₀0 hu₁0 ![u₀, u₁] (fun j => by fin_cases j <;> assumption)
      ?_ ?_
    · change mSb ![u₀, u₁] (mSb (fun _ : Unit => mX (R := K) (0 : Fin 2)) (fInv W)) = _
      rw [MvPowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.const (hasSubst_of_cc h0)) (mhs_pair hu₀0 hu₁0)]
      have hc0 := PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hfi0) (hasSubst_of_cc h0)
        (fInv W)
      exact (congr_arg (fun v : MvPowerSeries (Fin 2) K => pSb v (fInv W))
        (MvPowerSeries.subst_X (mhs_pair hu₀0 hu₁0) 0)).trans <| hc0.symm.trans ((congr_arg (pSb (mX (R := K) (0 : Fin 2)))
        hinv_inv).trans (PowerSeries.subst_X (hasSubst_of_cc h0)))
    · change mSb ![u₀, u₁] (mSb (fun _ : Unit => mX (R := K) (1 : Fin 2)) (fInv W)) = _
      rw [MvPowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.const (hasSubst_of_cc h1)) (mhs_pair hu₀0 hu₁0)]
      have hc1 := PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hfi0) (hasSubst_of_cc h1)
        (fInv W)
      exact (congr_arg (fun v : MvPowerSeries (Fin 2) K => pSb v (fInv W))
        (MvPowerSeries.subst_X (mhs_pair hu₀0 hu₁0) 1)).trans <| hc1.symm.trans ((congr_arg (pSb (mX (R := K) (1 : Fin 2)))
        hinv_inv).trans (PowerSeries.subst_X (hasSubst_of_cc h1)))
  have hadd := formalPt_add_of_indep W hW hu₀0 hu₁0 hinj
  have hpair := formalPt_add_pair W hW
  have heq_pts := (hnF.symm.trans (by rw [← hpair, neg_add, hn0, hn1])).trans hadd
  exact formalPt_eq_of_x_div_y W hW _ _ _ _ heq_pts

private lemma fge_comp {S : Type*} [CommRing S]
    {F₁ F₂ F₃ : MvPowerSeries (Fin 2) S}
    (hF₁ : mCC F₁ = 0)
    (hF₂ : mCC F₂ = 0)
    {f g : PowerSeries S}
    (hf0 : pCC f = 0) (hg0 : pCC g = 0)
    (hf : pSb F₁ f = mSb
      ![pSb (mX 0) f, pSb (mX 1) f] F₂)
    (hg : pSb F₂ g = mSb
      ![pSb (mX 0) g, pSb (mX 1) g] F₃) :
    pCC (pSb f g : PowerSeries S) = 0 ∧
      pSb F₁ (pSb f g : PowerSeries S) =
        mSb
          ![pSb (mX 0) (pSb f g : PowerSeries S),
            pSb (mX 1) (pSb f g : PowerSeries S)] F₃ := by
  have hfg0 : pCC (pSb f g : PowerSeries S) = 0 :=
    cc_sub0 hf0 hg0
  refine ⟨hfg0, ?_⟩
  have hfX : ∀ i : Fin 2, mCC
      (pSb (mX (R := S) i) f) = 0 :=
    fun i => cc_sub0 (by simp) hf0
  have hgX : ∀ i : Fin 2, mCC
      (pSb (mX (R := S) i) g) = 0 :=
    fun i => cc_sub0 (by simp) hg0
  have hhsF := mhs_pair (hfX 0) (hfX 1)
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hf0) (hasSubst_of_cc hF₁), hf]
  have hmid : pSb
      (mSb ![pSb (mX (R := S) (0 : Fin 2)) f,
        pSb (mX (R := S) (1 : Fin 2)) f] F₂) g =
      mSb ![pSb (mX (R := S) (0 : Fin 2)) f,
        pSb (mX (R := S) (1 : Fin 2)) f] (pSb F₂ g) := by
    symm
    exact MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.const (hasSubst_of_cc hF₂))
      hhsF g
  rw [hmid, hg, MvPowerSeries.subst_comp_subst_apply (mhs_pair (hgX 0) (hgX 1)) hhsF]
  refine congr_fun (congr_arg mSb ?_) F₃
  funext i; fin_cases i
  · have h0cc : mCC (mX (R := S) (0 : Fin 2)) = 0 := by simp
    refine (MvPowerSeries.subst_comp_subst_apply (R := S)
      (PowerSeries.HasSubst.const (hasSubst_of_cc h0cc)) hhsF g).trans ?_
    rw [PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hf0) (hasSubst_of_cc h0cc)]
    exact congr_arg (fun u : MvPowerSeries (Fin 2) S => pSb u g)
      (MvPowerSeries.subst_X hhsF 0)
  · have h1cc : mCC (mX (R := S) (1 : Fin 2)) = 0 := by simp
    refine (MvPowerSeries.subst_comp_subst_apply (R := S)
      (PowerSeries.HasSubst.const (hasSubst_of_cc h1cc)) hhsF g).trans ?_
    rw [PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hf0) (hasSubst_of_cc h1cc)]
    exact congr_arg (fun u : MvPowerSeries (Fin 2) S => pSb u g)
      (MvPowerSeries.subst_X hhsF 1)

private lemma fge_fadd {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) {f g : PowerSeries K}
    (hf : IsFormalGroupEnd (FGL W) f)
    (hg : IsFormalGroupEnd (FGL W) g) :
    let h : PowerSeries K := mSb ![f, g] (FGL W)
    IsFormalGroupEnd (FGL W) h ∧
      pCf 1 h = pCf 1 f + pCf 1 g := by
  let F := FGL W
  have hF0 := cc_fgl W
  let h : PowerSeries K := mSb ![f, g] F
  have hh0 : pCC h = 0 := cc_msub0 hf.1 hg.1 hF0
  have hcoeff1 : pCf 1 h = pCf 1 f + pCf 1 g := by
    change mCf (fSg () 1) h = _
    rw [coeff_mvSubst_pair_eq_sum hf.1 hg.1]
    have hsum : ((fSg () 1 : Unit →₀ ℕ).sum fun _ m => m) = 1 := by simp
    rw [hsum]
    have hprod_eq : Finset.range 2 ×ˢ Finset.range 2 = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
      ext p; simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]; omega
    rw [hprod_eq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      one_ne_zero, zero_ne_one, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
      and_false, false_and, Finsupp.single_zero, add_zero, zero_add, pow_zero, pow_one,
      mul_one, one_mul, mCf0]
    change mCC (FGL W) * _ +
      (mCf (fSg 0 1) (FGL W) * _ +
        (mCf (fSg 1 1) (FGL W) * _ + _)) = _
    rw [hF0, zero_mul, zero_add, cf_sg_fgl W 0, one_mul,
      cf_sg_fgl W 1, one_mul]
    have hfg1 : mCf (fSg () 1) (f * g) = 0 := by
      change pCf 1 (f * g) = 0
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, pCf0, hf.1, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, pCf0, hg.1, mul_zero]
    rw [hfg1, mul_zero, add_zero]; rfl

  have hfour : ∀ (a b c d : MvPowerSeries (Fin 2) K),
      mCC a = 0 → mCC b = 0 →
      mCC c = 0 → mCC d = 0 →
      mSb ![mSb ![a, b] F, mSb ![c, d] F] F =
        mSb ![mSb ![a, c] F, mSb ![b, d] F] F := by
    have hassoc : ∀ (x y z : MvPowerSeries (Fin 2) K),
        mCC x = 0 → mCC y = 0 →
        mCC z = 0 →
        mSb ![mSb ![x, y] F, z] F =
          mSb ![x, mSb ![y, z] F] F := by
      intro x y z hx hy hz
      have hhs : mHS ![x, y, z] :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> assumption
      have hsub : ∀ u v : MvPowerSeries (Fin 3) K,
          mCC u = 0 → mCC v = 0 →
          mSb ![x, y, z] (mSb ![u, v] F) =
            mSb ![mSb ![x, y, z] u,
              mSb ![x, y, z] v] F := fun u v hu hv => by
        rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hu hv) hhs]
        congr 1; ext i; fin_cases i <;> rfl
      have h := congr_arg (mSb ![x, y, z]) (fgl_assoc W hW)
      have hX : ∀ i : Fin 3, mCC
          (mX (R := K) i) = 0 := fun _ => by simp
      rw [hsub _ _ (cc_msub0 (hX 0) (hX 1) hF0) (hX 2),
        hsub _ _ (hX 0) (hX 1),
        hsub _ _ (hX 0) (cc_msub0 (hX 1) (hX 2) hF0),
        hsub _ _ (hX 1) (hX 2),
        MvPowerSeries.subst_X hhs 0, MvPowerSeries.subst_X hhs 1,
        MvPowerSeries.subst_X hhs 2] at h
      exact h
    have hcomm : ∀ (x y : MvPowerSeries (Fin 2) K),
        mCC x = 0 → mCC y = 0 →
        mSb ![x, y] F = mSb ![y, x] F := fun x y hx hy => by
      have h := congr_arg (mSb ![x, y]) (fgl_comm W hW)
      rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair (by simp) (by simp))
        (mhs_pair hx hy)] at h
      have : (fun s => mSb ![x, y]
          (![mX (R := K) 1, mX 0] s)) = ![y, x] := by
        ext i; fin_cases i <;> simp [MvPowerSeries.subst_X (mhs_pair hx hy)]
      rw [this] at h; exact h.symm
    intro a b c d ha hb hc hd
    have hbc := cc_msub0 hb hc hF0
    have hcb := cc_msub0 hc hb hF0
    have hcd := cc_msub0 hc hd hF0
    have hbd := cc_msub0 hb hd hF0
    rw [hassoc a b _ ha hb hcd, ← hassoc b c d hb hc hd, hcomm b c hb hc,
      hassoc c b d hc hb hd, ← hassoc a c _ ha hc hbd]
  refine ⟨⟨hh0, ?_⟩, hcoeff1⟩
  have hsub_h : ∀ (u : MvPowerSeries (Fin 2) K) (hu : mCC u = 0),
      pSb u h =
        mSb ![pSb u f, pSb u g] F := fun u hu => by
    change mSb (fun _ : Unit => u) (mSb ![f, g] F) = _
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hf.1 hg.1)
      (PowerSeries.HasSubst.const (hasSubst_of_cc hu))]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hsub_h F hF0, hf.2, hg.2, hsub_h _ (by simp), hsub_h _ (by simp)]
  exact hfour _ _ _ _
    (cc_sub0 (by simp) hf.1) (cc_sub0 (by simp) hf.1)
    (cc_sub0 (by simp) hg.1) (cc_sub0 (by simp) hg.1)

private noncomputable def nFE {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    ℕ → PowerSeries S
  | 0 => 0
  | n + 1 => mSb ![nFE W n, pX] (FGL W)

private noncomputable def iFE {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    ℤ → PowerSeries S
  | Int.ofNat n => nFE W n
  | Int.negSucc n => pSb (nFE W (n + 1)) (fInv W)

private lemma nFE_spec {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) (n : ℕ) :
    IsFormalGroupEnd (FGL W) (nFE W n) ∧
      pCf 1 (nFE W n) = (n : K) := by
  induction n with
  | zero => exact ⟨fge_zero W hW, by simp [nFE]⟩
  | succ k ih =>
    obtain ⟨hend, hc1⟩ := fge_fadd W hW ih.1 (fge_id W)
    refine ⟨hend, ?_⟩
    change pCf 1
      (mSb ![nFE W k, pX] (FGL W)) = _
    rw [hc1, ih.2, PowerSeries.coeff_one_X, Nat.cast_succ]

private lemma iFE_spec {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) (n : ℤ) :
    IsFormalGroupEnd (FGL W) (iFE W n) ∧
      pCf 1 (iFE W n) = (n : K) := by
  cases n with
  | ofNat m => simpa [iFE] using nFE_spec W hW m
  | negSucc m =>
    obtain ⟨hm, hmc⟩ := nFE_spec W hW (m + 1)
    have hfi := fge_fInv W hW
    have hcomp := fge_comp (cc_fgl W)
      (cc_fgl W) hm.1 hfi.1 hm.2 hfi.2
    refine ⟨hcomp, ?_⟩
    simp only [iFE]
    rw [cf1_sub hm.1, coeff_one_formalInv, hmc, Int.cast_negSucc]
    push_cast; ring

private lemma map_intFormalEnd {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (W : WeierstrassCurve S) (n : ℤ) :
    pMp φ (iFE W n) = iFE (W.map φ) n := by
  have hnat : ∀ m : ℕ, pCC (nFE W m) = 0 ∧
      pMp φ (nFE W m) = nFE (W.map φ) m := by
    intro m
    induction m with
    | zero => exact ⟨map_zero _, map_zero (pMp φ)⟩
    | succ k ih =>
      refine ⟨cc_msub0 ih.1 (pCCX (R := S))
        (cc_fgl W), ?_⟩
      simp only [nFE]
      have hm := mp_mSb φ ih.1 (pCCX (R := S))
        (FGL W)
      have hvec : ![pMp φ (nFE W k), pMp φ pX] =
          ![nFE (W.map φ) k, (pX : PowerSeries T)] := by
        funext i; fin_cases i
        · exact ih.2
        · exact PowerSeries.map_X φ
      rw [map_formalGroupLaw] at hm
      exact hm.trans (by congr 1)
  cases n with
  | ofNat m => exact (hnat m).2
  | negSucc m =>
    simp only [iFE]
    have hm := mp_pSb φ (hnat (m + 1)).1 (fInv W)
    have hmeq : mMp φ (nFE W (m + 1)) = nFE (W.map φ) (m + 1) := (hnat (m + 1)).2
    rw [hmeq, map_formalInv] at hm
    exact hm

private def curveE0 : WeierstrassCurve QGauss := ⟨0, 0, 0, -1, 0⟩

private def curveE1 : WeierstrassCurve QGauss := ⟨0, 0, 0, -11, -14⟩

private def curveW : WeierstrassCurve QGauss :=
  ⟨⟨0, 2⟩, ⟨1, 3⟩, 0, -14, ⟨-14, -12⟩⟩

private lemma isElliptic_E0 : curveE0.IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  have h : curveE0.Δ = 64 := by
    simp [curveE0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  rw [h]; norm_num

private lemma isElliptic_E1 : curveE1.IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  have h : curveE1.Δ = 512 := by
    simp [curveE1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  rw [h]; norm_num

private noncomputable def vcW : WeierstrassCurve.VariableChange QGauss := ⟨1, iG, iG, 0⟩

private lemma vcW_smul_E1 : vcW • curveE1 = curveW := by
  rw [WeierstrassCurve.variableChange_def]
  have h1 : (↑(1 : QGaussˣ)⁻¹ : QGauss) = 1 := by simp
  simp only [vcW, curveE1, curveW, h1, one_pow, one_mul]
  congr 1 <;> (apply QGauss.ext <;> (simp [sq, pow_three]; try ring))

private lemma isElliptic_W : curveW.IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  have h : curveW.Δ = 512 := by
    rw [← vcW_smul_E1, WeierstrassCurve.variableChange_Δ]
    simp [vcW, curveE1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  rw [h]; norm_num

private lemma iG_mem_coeffSubring_W : iG ∈ cSub curveW := by
  have ha1 : curveW.a₁ ∈ cSub curveW := Subring.subset_closure (Or.inl rfl)
  have ha2 : curveW.a₂ ∈ cSub curveW := Subring.subset_closure (Or.inr (Or.inl rfl))
  have heq : iG = curveW.a₂ - curveW.a₁ - 1 :=
    QGauss.ext (by simp [curveW]) (by simp [curveW]; ring)
  rw [heq]
  exact sub_mem (sub_mem ha2 ha1) (one_mem _)

private noncomputable def cmIMap (L : Type*) [Field L] [Algebra QGauss L] :
    (curveE0.toAffine.baseChange L).Point →+ (curveE0.toAffine.baseChange L).Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h =>
      Point.some (-x) (-(algebraMap QGauss L iG) * y) <|
        ns_of_eq curveE0 isElliptic_E0 <| by
          have heq := h.left
          rw [Affine.equation_iff] at heq ⊢
          have hi2 : (algebraMap QGauss L iG) ^ 2 = -1 := by
            rw [← map_pow, iG_sq, map_neg, map_one]
          simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE0,
            map_zero, map_neg, map_one] at heq ⊢
          linear_combination y ^ 2 * hi2 - heq
  map_zero' := rfl
  map_add' P Q := by
    have hi : (algebraMap QGauss L iG) ^ 2 = -1 := by rw [← map_pow, iG_sq, map_neg, map_one]
    have hi_ne : algebraMap QGauss L iG ≠ 0 := fun hc => by
      rw [hc, zero_pow two_ne_zero] at hi; exact (one_ne_zero (α := L)) (neg_eq_zero.mp hi.symm)
    have _ : CharZero L := charZero_of_qgauss L; have h2 : (2 : L) ≠ 0 := two_ne_zero
    cases P with
    | zero =>
      exact (zero_add _).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        exact (add_zero _).symm
      | some x₂ y₂ h₂ =>
        by_cases hx : x₁ = x₂
        · subst hx
          have hnegY : ∀ x y : L, (curveE0.toAffine.baseChange L).negY x y = -y := fun x y => by
            simp [Affine.negY, curveE0]
          by_cases hy : y₁ = -y₂
          · have hy' : y₁ = (curveE0.toAffine.baseChange L).negY x₁ y₂ := by rwa [hnegY]
            have hy2 : -(algebraMap QGauss L iG) * y₁ =
                (curveE0.toAffine.baseChange L).negY (-x₁) (-(algebraMap QGauss L iG) * y₂) := by
              rw [hnegY, hy]; ring
            rw [Point.add_of_Y_eq rfl hy',
              Point.add_of_Y_eq rfl hy2]
          · have hy' : y₁ ≠ (curveE0.toAffine.baseChange L).negY x₁ y₂ := by rwa [hnegY]
            have he1 := (Affine.equation_iff _ _).mp h₁.left
            have he2 := (Affine.equation_iff _ _).mp h₂.left
            have hyeq : y₁ = y₂ := by
              have : (y₁ - y₂) * (y₁ + y₂) = 0 := by
                simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                  WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                  WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE0,
                  map_zero, map_neg, map_one] at he1 he2
                linear_combination he1 - he2
              rcases mul_eq_zero.mp this with h | h
              · exact sub_eq_zero.mp h
              · exact absurd (eq_neg_of_add_eq_zero_left h) hy
            subst hyeq
            have hy1_ne : y₁ ≠ 0 := fun hc => hy (by simp [hc])
            have hy2' : -(algebraMap QGauss L iG) * y₁ ≠
                (curveE0.toAffine.baseChange L).negY (-x₁) (-(algebraMap QGauss L iG) * y₁) := by
              rw [hnegY]; intro hc
              have : 2 * (algebraMap QGauss L iG * y₁) = 0 := by linear_combination -hc
              exact mul_ne_zero h2 (mul_ne_zero hi_ne hy1_ne) this
            rw [Point.add_of_Y_ne hy',
              Point.add_of_Y_ne hy2']
            simp only [Point.some.injEq]
            have hsl1 : (curveE0.toAffine.baseChange L).slope x₁ x₁ y₁ y₁ =
                (3 * x₁ ^ 2 - 1) / (2 * y₁) := by
              rw [Affine.slope_of_Y_ne rfl hy']
              simp only [Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, curveE0,
                map_zero, map_neg, map_one]
              congr 1 <;> ring
            have hsl2 : (curveE0.toAffine.baseChange L).slope (-x₁) (-x₁)
                (-(algebraMap QGauss L iG) * y₁) (-(algebraMap QGauss L iG) * y₁) =
                (algebraMap QGauss L iG) * ((3 * x₁ ^ 2 - 1) / (2 * y₁)) := by
              rw [Affine.slope_of_Y_ne rfl hy2']
              simp only [Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, curveE0,
                map_zero, map_neg, map_one]
              rw [show -(algebraMap QGauss L iG) * y₁ -
                  (-(-(algebraMap QGauss L iG) * y₁) - 0 * -x₁ - 0) =
                  -(2 * (algebraMap QGauss L iG * y₁)) by ring]
              have hd_ne : -(2 * (algebraMap QGauss L iG * y₁)) ≠ 0 :=
                neg_ne_zero.mpr (mul_ne_zero h2 (mul_ne_zero hi_ne hy1_ne))
              have h2y_ne : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy1_ne
              rw [← mul_div_assoc, div_eq_div_iff hd_ne h2y_ne]
              linear_combination 2 * y₁ * (3 * x₁ ^ 2 - 1) * hi
            rw [hsl1, hsl2]
            refine ⟨?_, ?_⟩
            · simp only [Affine.addX, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                curveE0, map_zero]
              linear_combination -((3 * x₁ ^ 2 - 1) / (2 * y₁)) ^ 2 * hi
            · simp only [Affine.addY, Affine.negAddY,
                Affine.negY, Affine.addX,
                WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                curveE0, map_zero]
              linear_combination
                (algebraMap QGauss L iG) * ((3 * x₁ ^ 2 - 1) / (2 * y₁)) ^ 3 * hi
        · have hnx : -x₁ ≠ -x₂ := fun hc => hx (neg_inj.mp hc)
          rw [Point.add_of_X_ne hx,
            Point.add_of_X_ne hnx]
          simp only [Point.some.injEq]
          have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
          have hsl1 : (curveE0.toAffine.baseChange L).slope x₁ x₂ y₁ y₂ =
              (y₁ - y₂) / (x₁ - x₂) := Affine.slope_of_X_ne hx
          have hsl2 : (curveE0.toAffine.baseChange L).slope (-x₁) (-x₂)
              (-(algebraMap QGauss L iG) * y₁) (-(algebraMap QGauss L iG) * y₂) =
              (algebraMap QGauss L iG) * ((y₁ - y₂) / (x₁ - x₂)) := by
            rw [Affine.slope_of_X_ne hnx]
            have hnsub : -x₁ - -x₂ ≠ 0 := sub_ne_zero.mpr hnx
            field_simp [hsub, hnsub]; ring
          rw [hsl1, hsl2]
          let m := (y₁ - y₂) / (x₁ - x₂)
          refine ⟨?_, ?_⟩
          · simp only [Affine.addX, WeierstrassCurve.toAffine,
              WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
              curveE0, map_zero]
            linear_combination -m ^ 2 * hi
          · simp only [Affine.addY, Affine.negAddY,
              Affine.negY, Affine.addX,
              WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
              curveE0, map_zero]
            linear_combination (algebraMap QGauss L iG) * m ^ 3 * hi

private noncomputable def cmIEnd : EllipticEnd curveE0 :=
  ⟨fun L _ _ => cmIMap L,
    fun _ _ _ _ _ _ σ P => by
      cases P with
      | zero => rfl
      | some _ _ h =>
        simp [cmIMap, Point.map_some, AlgHom.commutes],
    Or.inr ⟨-mpX 0, 1, -mpC iG * mpX 1, 1,
      ⟨QGauss, inferInstance, inferInstance, 0, 0,
        ns_of_eq curveE0 isElliptic_E0
          ((Affine.equation_iff _ _).mpr (by
            change (0 : QGauss) ^ 2 + 0 * 0 * 0 + 0 * 0 =
              0 ^ 3 + 0 * 0 ^ 2 + algebraMap QGauss QGauss (-1) * 0 + 0; simp)),
        by simp, by simp⟩,
      fun L _ _ x y h _ _ => by
        have h1 : mpE ![x, y] (mpM (algebraMap QGauss L)
            (-mpX 0)) /
          mpE ![x, y] (mpM (algebraMap QGauss L) 1) = -x := by simp
        have h2 : mpE ![x, y] (mpM (algebraMap QGauss L)
            (-mpC iG * mpX 1)) /
          mpE ![x, y] (mpM (algebraMap QGauss L) 1) =
          -(algebraMap QGauss L iG) * y := by simp
        refine ⟨?_, ?_⟩
        · have h' : ∃ hns : (curveE0.toAffine.baseChange L).Nonsingular (-x)
              (-(algebraMap QGauss L iG) * y),
              cmIMap L (Point.some x y h) =
                Point.some (-x) (-(algebraMap QGauss L iG) * y) hns :=
            ⟨_, rfl⟩
          obtain ⟨hns, _⟩ := h'
          rwa [← h1, ← h2] at hns
        · change Point.some (-x) (-(algebraMap QGauss L iG) * y) _ = _
          rw [Point.some.injEq]
          exact ⟨h1.symm, h2.symm⟩⟩⟩

private lemma cmIMap_sq (L : Type*) [Field L] [Algebra QGauss L]
    (P : (curveE0.toAffine.baseChange L).Point) :
    cmIMap L (cmIMap L P) = -P := by
  have hi : (algebraMap QGauss L iG) ^ 2 = -1 := by rw [← map_pow, iG_sq, map_neg, map_one]
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    change Point.some (- -x)
        (-(algebraMap QGauss L iG) * (-(algebraMap QGauss L iG) * y)) _ = _
    rw [Point.some.injEq]
    refine ⟨neg_neg x, ?_⟩
    simp only [Affine.negY, WeierstrassCurve.toAffine,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
      curveE0, map_zero]
    linear_combination y * hi

private noncomputable def isoWEquiv (L : Type*) [Field L] [Algebra QGauss L] :
    (curveE1.toAffine.baseChange L).Point ≃+ (curveW.toAffine.baseChange L).Point where
  toFun P := match P with
    | 0 => 0
    | Point.some s Y h =>
      let j := algebraMap QGauss L iG
      Point.some (s - j) (Y - j * (s - j)) <|
        ns_of_eq curveW isElliptic_W <| by
          have heq := (Affine.equation_iff _ _).mp h.left
          have hj : j ^ 2 = -1 := by simp only [j, ← map_pow, iG_sq, map_neg, map_one]
          rw [Affine.equation_iff]
          have ha1 : algebraMap QGauss L curveW.a₁ = 2 * j := by
            have : curveW.a₁ = 2 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          have ha2 : algebraMap QGauss L curveW.a₂ = 1 + 3 * j := by
            have : curveW.a₂ = 1 + 3 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          have ha4 : algebraMap QGauss L curveW.a₄ = -14 := by
            have : curveW.a₄ = -14 := rfl; rw [this]; simp [map_ofNat]
          have ha6 : algebraMap QGauss L curveW.a₆ = -14 - 12 * j := by
            have : curveW.a₆ = -14 - 12 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _
          simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq ⊢
          rw [ha3]
          simp only [curveE1, map_zero] at heq
          rw [ha1, ha2, ha4, ha6]
          simp only [map_neg, map_ofNat] at heq
          linear_combination heq + (-s ^ 2 + (2 * j + 3) * s - j ^ 2 - 2 * j) * hj
  invFun Q := match Q with
    | 0 => 0
    | Point.some x y h =>
      let j := algebraMap QGauss L iG
      Point.some (x + j) (y + j * x) <|
        ns_of_eq curveE1 isElliptic_E1 <| by
          have heq := (Affine.equation_iff _ _).mp h.left
          have hj : j ^ 2 = -1 := by simp only [j, ← map_pow, iG_sq, map_neg, map_one]
          have ha1 : algebraMap QGauss L curveW.a₁ = 2 * j := by
            have : curveW.a₁ = 2 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          have ha2 : algebraMap QGauss L curveW.a₂ = 1 + 3 * j := by
            have : curveW.a₂ = 1 + 3 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          have ha4 : algebraMap QGauss L curveW.a₄ = -14 := by
            have : curveW.a₄ = -14 := rfl; rw [this]; simp [map_ofNat]
          have ha6 : algebraMap QGauss L curveW.a₆ = -14 - 12 * j := by
            have : curveW.a₆ = -14 - 12 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
            rw [this]; simp [j, map_ofNat]
          rw [Affine.equation_iff]
          have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _
          simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq ⊢
          rw [ha3] at heq
          simp only [curveE1, map_zero]
          rw [ha1, ha2, ha4, ha6] at heq
          simp only [map_neg, map_ofNat]
          linear_combination heq + (x ^ 2 - 3 * x - j) * hj
  left_inv P := by
    cases P with
    | zero => rfl
    | some _ _ h => simp
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some _ _ h => simp
  map_add' P Q := by
    let j := algebraMap QGauss L iG
    have hj : j ^ 2 = -1 := by simp only [j, ← map_pow, iG_sq, map_neg, map_one]
    have ha1 : algebraMap QGauss L curveW.a₁ = 2 * j := by
      have : curveW.a₁ = 2 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
      rw [this]; simp [j, map_ofNat]
    have ha2 : algebraMap QGauss L curveW.a₂ = 1 + 3 * j := by
      have : curveW.a₂ = 1 + 3 * iG := QGauss.ext (by simp [curveW]) (by simp [curveW])
      rw [this]; simp [j, map_ofNat]
    have ha4 : algebraMap QGauss L curveW.a₄ = -14 := by
      have : curveW.a₄ = -14 := rfl; rw [this]; simp [map_ofNat]
    cases P with
    | zero =>
      exact (zero_add _).symm
    | some s₁ Y₁ h₁ =>
      cases Q with
      | zero =>
        exact (add_zero _).symm
      | some s₂ Y₂ h₂ =>
        have hnegE1 : ∀ s Y : L, (curveE1.toAffine.baseChange L).negY s Y = -Y := fun s Y => by
          simp [Affine.negY, curveE1]
        have hnegW : ∀ x y : L, (curveW.toAffine.baseChange L).negY x y = -y - 2 * j * x :=
          fun x y => by have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _; simp only [Affine.negY, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, ha1, ha3]; ring
        by_cases hs : s₁ = s₂
        · subst hs
          by_cases hY : Y₁ = -Y₂
          · have hY1 : Y₁ = (curveE1.toAffine.baseChange L).negY s₁ Y₂ := by rwa [hnegE1]
            have hY2 : Y₁ - j * (s₁ - j) =
                (curveW.toAffine.baseChange L).negY (s₁ - j) (Y₂ - j * (s₁ - j)) := by
              rw [hnegW, hY]; ring
            rw [Point.add_of_Y_eq rfl hY1,
              Point.add_of_Y_eq rfl hY2]
          · have hY1 : Y₁ ≠ (curveE1.toAffine.baseChange L).negY s₁ Y₂ := by rwa [hnegE1]
            have hY2 : Y₁ - j * (s₁ - j) ≠
                (curveW.toAffine.baseChange L).negY (s₁ - j) (Y₂ - j * (s₁ - j)) := by
              rw [hnegW]; intro hc; apply hY; linear_combination hc
            have he1 := (Affine.equation_iff _ _).mp h₁.left
            have he2 := (Affine.equation_iff _ _).mp h₂.left
            have hYeq : Y₁ = Y₂ := by
              have : (Y₁ - Y₂) * (Y₁ + Y₂) = 0 := by
                simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                  WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                  WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE1, map_zero] at he1 he2
                linear_combination he1 - he2
              exact (mul_eq_zero.mp this).elim sub_eq_zero.mp
                (fun h => absurd (eq_neg_of_add_eq_zero_left h) hY)
            subst hYeq
            have h2Y : 2 * Y₁ ≠ 0 := fun hc => hY (by linear_combination hc)
            rw [Point.add_of_Y_ne hY1,
              Point.add_of_Y_ne hY2]
            simp only [Point.some.injEq]
            have hsl1 : (curveE1.toAffine.baseChange L).slope s₁ s₁ Y₁ Y₁ =
                (3 * s₁ ^ 2 - 11) / (2 * Y₁) := by
              rw [Affine.slope_of_Y_ne rfl hY1]
              simp only [Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, curveE1, map_zero]
              simp only [map_neg, map_ofNat]; congr 1 <;> ring
            have hsl2 : (curveW.toAffine.baseChange L).slope (s₁ - j) (s₁ - j)
                (Y₁ - j * (s₁ - j)) (Y₁ - j * (s₁ - j)) =
                (3 * s₁ ^ 2 - 11) / (2 * Y₁) - j := by
              rw [Affine.slope_of_Y_ne rfl hY2]
              have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _
              simp only [Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, ha3]
              rw [ha1, ha2, ha4]
              have hden : Y₁ - j * (s₁ - j) -
                  (-(Y₁ - j * (s₁ - j)) - 2 * j * (s₁ - j) - 0) = 2 * Y₁ := by ring
              rw [hden, div_sub' h2Y, div_eq_div_iff h2Y h2Y]; linear_combination 2 * Y₁ * (2 * s₁ - 2 * j - 3) * hj
            rw [hsl1, hsl2]
            let m := (3 * s₁ ^ 2 - 11) / (2 * Y₁)
            refine ⟨?_, ?_⟩
            · simp only [Affine.addX, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                curveE1, map_zero]
              rw [ha1, ha2]; linear_combination hj
            · have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _
              simp only [Affine.addY, Affine.negAddY,
                Affine.negY, Affine.addX,
                WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                curveE1, map_zero, ha3]
              rw [ha1, ha2]; linear_combination -(m + j) * hj
        · have hns : s₁ - j ≠ s₂ - j := fun hc => hs (sub_left_inj.mp hc)
          rw [Point.add_of_X_ne hs,
            Point.add_of_X_ne hns]
          simp only [Point.some.injEq]
          have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
          have hsl1 : (curveE1.toAffine.baseChange L).slope s₁ s₂ Y₁ Y₂ =
              (Y₁ - Y₂) / (s₁ - s₂) := Affine.slope_of_X_ne hs
          have hsl2 : (curveW.toAffine.baseChange L).slope (s₁ - j) (s₂ - j)
              (Y₁ - j * (s₁ - j)) (Y₂ - j * (s₂ - j)) =
              (Y₁ - Y₂) / (s₁ - s₂) - j := by
            rw [Affine.slope_of_X_ne hns]
            have : s₁ - j - (s₂ - j) = s₁ - s₂ := by ring
            rw [this]; field_simp [hsub]; ring
          rw [hsl1, hsl2]
          let m := (Y₁ - Y₂) / (s₁ - s₂)
          refine ⟨?_, ?_⟩
          · simp only [Affine.addX, WeierstrassCurve.toAffine,
              WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
              curveE1, map_zero]
            rw [ha1, ha2]; linear_combination hj
          · have ha3 : algebraMap QGauss L curveW.a₃ = 0 := map_zero _
            simp only [Affine.addY, Affine.negAddY,
              Affine.negY, Affine.addX,
              WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
              curveE1, map_zero, ha3]
            rw [ha1, ha2]; linear_combination -(m + j) * hj

private lemma velu2_eq {L : Type*} [Field L] {a₂ c : L} {x y : L} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + c * x) :
    (y * (1 - c / x ^ 2)) ^ 2 =
      (x + c / x) ^ 3 + a₂ * (x + c / x) ^ 2 - 4 * c * (x + c / x) - 4 * a₂ * c := by
  field_simp [hx]
  linear_combination (x ^ 2 - c) ^ 2 * heq

private lemma h_dbl_y_L {L : Type*} [Field L] {m y p t c z u : L}
    (h4 : (4 : L) ≠ 0) (h8 : (8 : L) ≠ 0)
    (hy0 : y ≠ 0) (hp0 : p ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hyz : y ^ 2 = z) :
    -((m / (2 * y) * (p ^ 2 / (4 * y ^ 2) - t) + y)) * (p ^ 4 - 16 * c * z ^ 2) /
        (p ^ 4 * u ^ 3) =
      -(t ^ 2 * (m * (p ^ 2 - 4 * z * t) + 8 * z ^ 2) * (p ^ 4 - 16 * c * z ^ 2)) /
        (8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3) := by
  have hpu : p ^ 4 * u ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hp0) (pow_ne_zero 3 hu)
  have h8y : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy0)
  have hd : 8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3 ≠ 0 := by
    rw [show 8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3 = 8 * y ^ 3 * (t ^ 2 * (p ^ 4 * u ^ 3)) by ring]
    exact mul_ne_zero h8y (mul_ne_zero (pow_ne_zero 2 ht) hpu)
  rw [div_eq_div_iff hpu hd]
  have e1 : p ^ 2 / (4 * y ^ 2) - t = (p ^ 2 - 4 * z * t) / (4 * y ^ 2) := by
    rw [div_sub' (mul_ne_zero h4 (pow_ne_zero 2 hy0)), hyz]
  have e2 : (m / (2 * y) * ((p ^ 2 - 4 * z * t) / (4 * y ^ 2)) + y) * (8 * y ^ 3) =
      m * (p ^ 2 - 4 * z * t) + 8 * z ^ 2 := by
    rw [div_mul_div_comm, show 2 * y * (4 * y ^ 2) = 8 * y ^ 3 by ring, add_mul,
      div_mul_cancel₀ _ h8y]
    linear_combination (8 * y ^ 2 + 8 * z) * hyz
  rw [e1]; linear_combination -t ^ 2 * (p ^ 4 - 16 * c * z ^ 2) * (p ^ 4 * u ^ 3) * e2

private lemma h_dbl_y_R {L : Type*} [Field L] {M u y p c r t z : L}
    (htwo : (2 : L) ≠ 0) (h4 : (4 : L) ≠ 0) (h8 : (8 : L) ≠ 0)
    (hy0 : y ≠ 0) (hp0 : p ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hyz : y ^ 2 = z) :
    -(M / (2 * u * y * p) *
        ((p ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / p ^ 2 + r) / u ^ 2 -
          (t ^ 2 + r * t + c) / t / u ^ 2) + y * (p / t ^ 2) / u ^ 3) =
      -(p * (t * M * (t * p ^ 4 + 16 * c * t * z ^ 2 - 4 * z * (t ^ 2 + c) * p ^ 2) +
          8 * z ^ 2 * p ^ 4)) / (8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3) := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy0)
  have h2u : 2 * u * y * p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hu) hy0) hp0
  have hd : 8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hy0)) ht2) (pow_ne_zero 4 hp0)) hu3
  rw [eq_div_iff hd]
  have eA : (p ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / p ^ 2 + r - (t ^ 2 + r * t + c) / t) *
      (4 * y ^ 2 * p ^ 2 * t) =
      t * p ^ 4 + 16 * c * t * z ^ 2 - 4 * z * (t ^ 2 + c) * p ^ 2 := by
    have d1 := div_mul_cancel₀ (p ^ 2) h4y2
    have d2 := div_mul_cancel₀ (4 * c * y ^ 2) hp2
    have d3 := div_mul_cancel₀ (t ^ 2 + r * t + c) ht
    linear_combination p ^ 2 * t * d1 + 4 * y ^ 2 * t * d2 - 4 * y ^ 2 * p ^ 2 * d3 +
      (16 * c * t * (y ^ 2 + z) - 4 * p ^ 2 * (t ^ 2 + c)) * hyz
  have eB : M / (2 * u * y * p) *
      ((p ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / p ^ 2 + r) / u ^ 2 -
        (t ^ 2 + r * t + c) / t / u ^ 2) * (8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3) =
      p * t * M * (t * p ^ 4 + 16 * c * t * z ^ 2 - 4 * z * (t ^ 2 + c) * p ^ 2) := by
    rw [← sub_div, div_mul_div_comm,
      show 8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3 =
        (2 * u * y * p * u ^ 2) * ((4 * y ^ 2 * p ^ 2 * t) * (p * t)) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h2u (pow_ne_zero 2 hu))]
    linear_combination M * p * t * eA
  have eC : y * (p / t ^ 2) / u ^ 3 * (8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3) = 8 * z ^ 2 * p ^ 5 := by
    rw [mul_div_assoc', div_div,
      show 8 * y ^ 3 * t ^ 2 * p ^ 4 * u ^ 3 = (t ^ 2 * u ^ 3) * (8 * y ^ 3 * p ^ 4) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero ht2 hu3)]
    linear_combination 8 * p ^ 5 * (y ^ 2 + z) * hyz
  linear_combination -eB - eC

private lemma h_dbl_x_alg {L : Type*} [Field L] {t c r y u : L}
    (htwo : (2 : L) ≠ 0) (h4 : (4 : L) ≠ 0) (ht : t ≠ 0) (hy0 : y ≠ 0)
    (htc : t ^ 2 - c ≠ 0) (hu : u ≠ 0) (he : y ^ 2 = t ^ 3 + 3 * r * t ^ 2 + c * t) :
    (3 * ((t ^ 2 + r * t + c) / t / u ^ 2) ^ 2 + (-4 * c - 3 * r ^ 2) / u ^ 4) /
        (y * ((t ^ 2 - c) / t ^ 2) / u ^ 3 - -(y * ((t ^ 2 - c) / t ^ 2) / u ^ 3)) =
      (3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) /
        (2 * u * y * (t ^ 2 - c)) ∧
    ((t ^ 2 - c) ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / (t ^ 2 - c) ^ 2 + r) / u ^ 2 =
      ((3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) /
        (2 * u * y * (t ^ 2 - c))) ^ 2 - 2 * ((t ^ 2 + r * t + c) / t / u ^ 2) := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have h2u : 2 * u * y * (t ^ 2 - c) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hu) hy0) htc
  refine ⟨?_, ?_⟩
  · have hden : y * ((t ^ 2 - c) / t ^ 2) / u ^ 3 - -(y * ((t ^ 2 - c) / t ^ 2) / u ^ 3) =
        2 * y * (t ^ 2 - c) / (t ^ 2 * u ^ 3) := by
      rw [sub_neg_eq_add, ← two_mul, ← mul_div_assoc, ← mul_assoc, ← mul_div_assoc, div_div]
    have hnum : 3 * ((t ^ 2 + r * t + c) / t / u ^ 2) ^ 2 + (-4 * c - 3 * r ^ 2) / u ^ 4 =
        (3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) / (t ^ 2 * u ^ 4) := by
      rw [div_div, div_pow, mul_pow, show (u ^ 2) ^ 2 = u ^ 4 by ring, mul_div_assoc',
        div_add_div _ _ (mul_ne_zero ht2 hu4) hu4,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero ht2 hu4) hu4) (mul_ne_zero ht2 hu4)]
      ring
    rw [hden, hnum, div_eq_div_iff
      (div_ne_zero (mul_ne_zero (mul_ne_zero htwo hy0) htc) (mul_ne_zero ht2 (pow_ne_zero 3 hu))) h2u,
      div_mul_eq_mul_div, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero ht2 hu4) (mul_ne_zero ht2 (pow_ne_zero 3 hu))]
    ring
  · have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy0)
    have htc2 : (t ^ 2 - c) ^ 2 ≠ 0 := pow_ne_zero 2 htc
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4y2 htc2) ht) hu2)
    have d1 := div_mul_cancel₀ ((t ^ 2 - c) ^ 2) h4y2
    have d2 := div_mul_cancel₀ (4 * c * y ^ 2) htc2
    have d3 := div_mul_cancel₀ ((t ^ 2 - c) ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / (t ^ 2 - c) ^ 2 + r) hu2
    have d4 := div_mul_cancel₀ ((3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) ^ 2)
      (pow_ne_zero 2 h2u)
    have d5 := div_mul_cancel₀ ((t ^ 2 + r * t + c) / t) hu2
    have d6 := div_mul_cancel₀ (t ^ 2 + r * t + c) ht
    have hsq : (2 * u * y * (t ^ 2 - c)) ^ 2 = 4 * y ^ 2 * (t ^ 2 - c) ^ 2 * u ^ 2 := by ring
    rw [hsq] at d4; rw [div_pow, hsq]
    linear_combination 4 * y ^ 2 * (t ^ 2 - c) ^ 2 * t * d3 +
      (t ^ 2 - c) ^ 2 * t * d1 + 4 * y ^ 2 * t * d2 - t * d4 +
      8 * y ^ 2 * (t ^ 2 - c) ^ 2 * (t * d5 + d6) +
      (16 * c * t * (y ^ 2 + t ^ 3 + 3 * r * t ^ 2 + c * t) +
        (4 * r * t + 8 * (t ^ 2 + r * t + c)) * (t ^ 2 - c) ^ 2) * he

private lemma h_chord_alg {L : Type*} [Field L]
    {r c u t₁ t₂ t₃ y₁ y₂ m b : L}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : t₃ ≠ 0) (hu : u ≠ 0) (hb : b ≠ 0)
    (htdiff : t₁ - t₂ ≠ 0) (htc : t₁ * t₂ - c ≠ 0)
    (hy1 : y₁ = m * t₁ + b) (hy2 : y₂ = m * t₂ + b)
    (hv1 : t₁ + t₂ + t₃ = m ^ 2 - 3 * r)
    (hv2 : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = c - 2 * m * b)
    (hv3 : t₁ * t₂ * t₃ = b ^ 2) :
    (y₁ * (1 - c / t₁ ^ 2) / u ^ 3 - y₂ * (1 - c / t₂ ^ 2) / u ^ 3) /
        ((t₁ + c / t₁ + r) / u ^ 2 - (t₂ + c / t₂ + r) / u ^ 2) = (m - c / b) / u ∧
    (t₃ + c / t₃ + r) / u ^ 2 =
      ((m - c / b) / u) ^ 2 - (t₁ + c / t₁ + r) / u ^ 2 - (t₂ + c / t₂ + r) / u ^ 2 ∧
    -(m * (t₃ - t₁) + y₁) * (1 - c / t₃ ^ 2) / u ^ 3 =
      -(((m - c / b) / u) * ((t₃ + c / t₃ + r) / u ^ 2 - (t₁ + c / t₁ + r) / u ^ 2) +
        y₁ * (1 - c / t₁ ^ 2) / u ^ 3) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have ht12 : t₁ ^ 2 ≠ 0 := pow_ne_zero 2 ht₁
  have ht22 : t₂ ^ 2 ≠ 0 := pow_ne_zero 2 ht₂
  have ht32 : t₃ ^ 2 ≠ 0 := pow_ne_zero 2 ht₃
  have hd1 := div_mul_cancel₀ c ht₁
  have hd2 := div_mul_cancel₀ c ht₂
  have hd3 := div_mul_cancel₀ c ht₃
  have hd12 := div_mul_cancel₀ c ht12
  have hd22 := div_mul_cancel₀ c ht22
  have hd32 := div_mul_cancel₀ c ht32
  have hdb := div_mul_cancel₀ c hb
  have hs12 : (t₁ + c / t₁ + r) / u ^ 2 - (t₂ + c / t₂ + r) / u ^ 2 =
      (t₁ - t₂) * (t₁ * t₂ - c) / (t₁ * t₂ * u ^ 2) := by
    rw [← sub_div, div_eq_div_iff hu2 (mul_ne_zero (mul_ne_zero ht₁ ht₂) hu2)]
    linear_combination u ^ 2 * t₂ * hd1 - u ^ 2 * t₁ * hd2
  have hs12_ne : (t₁ + c / t₁ + r) / u ^ 2 - (t₂ + c / t₂ + r) / u ^ 2 ≠ 0 := by
    rw [hs12]; exact div_ne_zero (mul_ne_zero htdiff htc) (mul_ne_zero (mul_ne_zero ht₁ ht₂) hu2)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hs12_ne, hs12]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht12 ht22) (mul_ne_zero hb hu3))
    have e0 := div_mul_cancel₀ (y₁ * (1 - c / t₁ ^ 2) - y₂ * (1 - c / t₂ ^ 2)) hu3
    have e1 := div_mul_cancel₀ ((m - c / b) * ((t₁ - t₂) * (t₁ * t₂ - c)))
      (mul_ne_zero (mul_ne_zero ht₁ ht₂) hu3)
    rw [← sub_div, div_mul_div_comm, show u * (t₁ * t₂ * u ^ 2) = t₁ * t₂ * u ^ 3 by ring]
    have eL : (y₁ * (1 - c / t₁ ^ 2) - y₂ * (1 - c / t₂ ^ 2)) / u ^ 3 * (t₁ ^ 2 * t₂ ^ 2 * (b * u ^ 3)) =
        b * (y₁ * (t₁ ^ 2 - c) * t₂ ^ 2 - y₂ * (t₂ ^ 2 - c) * t₁ ^ 2) := by
      linear_combination t₁ ^ 2 * t₂ ^ 2 * b * e0 - b * y₁ * t₂ ^ 2 * hd12 + b * y₂ * t₁ ^ 2 * hd22
    have eR : (m - c / b) * ((t₁ - t₂) * (t₁ * t₂ - c)) / (t₁ * t₂ * u ^ 3) *
        (t₁ ^ 2 * t₂ ^ 2 * (b * u ^ 3)) =
        (m * b - c) * t₁ * t₂ * (t₁ - t₂) * (t₁ * t₂ - c) := by
      linear_combination t₁ * t₂ * b * e1 - t₁ * t₂ * (t₁ - t₂) * (t₁ * t₂ - c) * hdb
    rw [eL, eR, hy1, hy2]
    linear_combination c * (t₁ - t₂) * (t₁ * t₂ * hv2 - (t₁ + t₂) * hv3)
  · apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero ht₁ ht₂) ht₃)
      (mul_ne_zero (pow_ne_zero 2 hb) hu2))
    have e1 := div_mul_cancel₀ (t₁ + c / t₁ + r) hu2
    have e2 := div_mul_cancel₀ (t₂ + c / t₂ + r) hu2
    have e3 := div_mul_cancel₀ (t₃ + c / t₃ + r) hu2
    have em := div_mul_cancel₀ ((m - c / b) ^ 2) hu2
    rw [div_pow]
    linear_combination t₁ * t₂ * t₃ * b ^ 2 * (e3 - em + e1 + e2) +
      b ^ 2 * (t₁ * t₂ * hd3 + t₂ * t₃ * hd1 + t₁ * t₃ * hd2) +
      t₁ * t₂ * t₃ * (2 * m * b - c - c / b * b) * hdb +
      b ^ 2 * t₁ * t₂ * t₃ * hv1 + c * b ^ 2 * hv2 - c * (c - 2 * m * b) * hv3
  · apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht12 ht32) (mul_ne_zero hb hu3))
    have eL := div_mul_cancel₀ (-(m * (t₃ - t₁) + y₁) * (1 - c / t₃ ^ 2)) hu3
    have eY := div_mul_cancel₀ (y₁ * (1 - c / t₁ ^ 2)) hu3
    have es := div_mul_cancel₀ ((m - c / b) * (t₃ + c / t₃ + r - (t₁ + c / t₁ + r))) hu3
    rw [← sub_div, div_mul_div_comm, show u * u ^ 2 = u ^ 3 by ring]
    have eA : (-(m * (t₃ - t₁) + y₁) * (1 - c / t₃ ^ 2) / u ^ 3 +
        ((m - c / b) * (t₃ + c / t₃ + r - (t₁ + c / t₁ + r)) / u ^ 3 +
          y₁ * (1 - c / t₁ ^ 2) / u ^ 3)) * (t₁ ^ 2 * t₃ ^ 2 * (b * u ^ 3)) =
        -(m * (t₃ - t₁) + y₁) * (t₃ ^ 2 - c) * t₁ ^ 2 * b +
        (m * b - c) * ((t₃ ^ 2 + c) * t₁ - (t₁ ^ 2 + c) * t₃) * t₁ * t₃ +
        y₁ * (t₁ ^ 2 - c) * t₃ ^ 2 * b := by
      linear_combination t₁ ^ 2 * t₃ ^ 2 * b * (eL + es + eY) +
        t₁ ^ 2 * b * (m * (t₃ - t₁) + y₁) * hd32 - t₃ ^ 2 * b * y₁ * hd12 +
        (m * b - c) * (t₁ ^ 2 * t₃ * hd3 - t₁ * t₃ ^ 2 * hd1) -
        t₁ ^ 2 * t₃ ^ 2 * (t₃ + c / t₃ - t₁ - c / t₁) * hdb
    apply eq_of_sub_eq_zero; rw [← sub_mul, sub_neg_eq_add, eA, hy1]
    linear_combination c * (t₃ - t₁) * (-t₁ * t₃ * hv2 + (t₁ + t₃) * hv3)

private lemma h_lem_alg {L : Type*} [Field L] {a c₁ u c₂ sn d : L}
    (ha : a ≠ 0) (hu : u ≠ 0) (hdiff : a ^ 2 - u ^ 2 ≠ 0) (hsn : sn ≠ 0) (hd : d ≠ 0)
    (e1 : c₁ ^ 2 = 1 - a ^ 4) (e2 : c₂ ^ 2 = 1 - u ^ 4)
    (hsn_def : sn = a * c₂ + u * c₁) (hd_def : d = 1 + a ^ 2 * u ^ 2) :
    (-c₁ / a ^ 3 - -c₂ / u ^ 3) / (1 / a ^ 2 - 1 / u ^ 2) =
      (c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2)) ∧
    ((c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2))) ^ 2 - 1 / a ^ 2 - 1 / u ^ 2 =
      1 / (sn / d) ^ 2 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hden : 1 / a ^ 2 - 1 / u ^ 2 = -(a ^ 2 - u ^ 2) / (a ^ 2 * u ^ 2) := by
    rw [div_sub_div _ _ ha2 hu2]; congr 1; ring
  have hne : 1 / a ^ 2 - 1 / u ^ 2 ≠ 0 := by
    rw [hden]; exact div_ne_zero (neg_ne_zero.mpr hdiff) (mul_ne_zero ha2 hu2)
  have hau : a * u * (a ^ 2 - u ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero ha hu) hdiff
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hne, hden, div_sub_div _ _ (pow_ne_zero 3 ha) (pow_ne_zero 3 hu),
      div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 3 hu))
        (mul_ne_zero hau (mul_ne_zero ha2 hu2))]
    ring
  · have hsn2_ne : sn ^ 2 ≠ 0 := pow_ne_zero 2 hsn
    have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    rw [div_pow, div_pow, one_div_div]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hau) (mul_ne_zero ha2 hu2)) hsn2_ne)
    have k1 := div_mul_cancel₀ ((c₁ * u ^ 3 - c₂ * a ^ 3) ^ 2) (pow_ne_zero 2 hau)
    have k2 := div_mul_cancel₀ (1 : L) ha2
    have k3 := div_mul_cancel₀ (1 : L) hu2
    have k4 := div_mul_cancel₀ (d ^ 2) hsn2_ne
    have hsn2 : sn ^ 2 = a ^ 2 * (1 - u ^ 4) + u ^ 2 * (1 - a ^ 4) + 2 * a * u * c₁ * c₂ := by
      rw [hsn_def]; linear_combination u ^ 2 * e1 + a ^ 2 * e2
    have hnum2 : (c₁ * u ^ 3 - c₂ * a ^ 3) ^ 2 =
        u ^ 6 * (1 - a ^ 4) + a ^ 6 * (1 - u ^ 4) - 2 * a ^ 3 * u ^ 3 * c₁ * c₂ := by
      linear_combination u ^ 6 * e1 + a ^ 6 * e2
    have hc12 : (c₁ * c₂) ^ 2 = (1 - a ^ 4) * (1 - u ^ 4) := by rw [mul_pow, e1, e2]
    have hpol : ((c₁ * u ^ 3 - c₂ * a ^ 3) ^ 2 - (a ^ 2 + u ^ 2) * (a ^ 2 - u ^ 2) ^ 2) * sn ^ 2 =
        (a * u * (a ^ 2 - u ^ 2)) ^ 2 * d ^ 2 := by
      rw [hsn2, hnum2, hd_def]; linear_combination -4 * a ^ 4 * u ^ 4 * hc12
    have _ := hd2_ne
    linear_combination a ^ 2 * u ^ 2 * sn ^ 2 * k1 -
      (a * u * (a ^ 2 - u ^ 2)) ^ 2 * sn ^ 2 * (u ^ 2 * k2 + a ^ 2 * k3) -
      (a * u * (a ^ 2 - u ^ 2)) ^ 2 * a ^ 2 * u ^ 2 * k4 + a ^ 2 * u ^ 2 * hpol

private lemma short_isog_dbl_y_eq {L : Type*} [Field L] (t r c u y z : L)
    (htwo : (2 : L) ≠ 0) (h4 : (4 : L) ≠ 0) (hy0 : y ≠ 0)
    (htc_ne : t ^ 2 - c ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hyz : y ^ 2 = z) (hz : z = t ^ 3 + 3 * r * t ^ 2 + c * t) :
    -(((3 * t ^ 2 + 6 * r * t + c) / (2 * y) * ((t ^ 2 - c) ^ 2 / (4 * y ^ 2) - t) + y)) *
        ((t ^ 2 - c) ^ 4 - 16 * c * z ^ 2) / ((t ^ 2 - c) ^ 4 * u ^ 3) =
      -((3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) /
          (2 * u * y * (t ^ 2 - c)) *
          (((t ^ 2 - c) ^ 2 / (4 * y ^ 2) + 4 * c * y ^ 2 / (t ^ 2 - c) ^ 2 + r) / u ^ 2 -
            (t ^ 2 + r * t + c) / t / u ^ 2) +
        y * ((t ^ 2 - c) / t ^ 2) / u ^ 3) := by
  let q := t ^ 2 + 3 * r * t + c
  let p := t ^ 2 - c
  let m := 3 * t ^ 2 + 6 * r * t + c
  let M := 3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2
  let Q := t ^ 4 + 6 * r * t ^ 3 + 6 * c * t ^ 2 + 6 * r * c * t + c ^ 2
  have hzq : z = t * q := by dsimp only [q]; linear_combination hz
  have hf1 : m * (p ^ 2 - 4 * z * t) + 8 * z ^ 2 = -p * Q := by
    rw [hzq]; dsimp only [p, m, Q, q]; ring
  have hf2 : M - Q = 2 * p ^ 2 := by dsimp only [M, Q, p]; ring
  have hf3 : (M + Q + 8 * q ^ 2) * p ^ 2 + 32 * c * t ^ 2 * q ^ 2 - 4 * q * (t ^ 2 + c) * M = 0 := by
    dsimp only [M, Q, p, q]; ring
  have hpoly : t ^ 2 * (m * (p ^ 2 - 4 * z * t) + 8 * z ^ 2) * (p ^ 4 - 16 * c * z ^ 2) =
      p * (t * M * (t * p ^ 4 + 16 * c * t * z ^ 2 - 4 * z * (t ^ 2 + c) * p ^ 2) +
        8 * z ^ 2 * p ^ 4) := by
    rw [hf1, hzq]
    linear_combination -p * t ^ 2 * p ^ 2 * hf3 - 16 * c * p * t ^ 4 * q ^ 2 * hf2
  have h8 : (8 : L) ≠ 0 := by rw [show (8 : L) = 2 * 4 by ring]; exact mul_ne_zero htwo h4
  have hp0 : p ≠ 0 := htc_ne
  have hL := h_dbl_y_L (m := m) (c := c) h4 h8 hy0 hp0 ht hu hyz
  have hR := h_dbl_y_R (M := M) (c := c) (r := r) htwo h4 h8 hy0 hp0 ht hu hyz
  exact hL.trans (by rw [hpoly]; exact hR.symm)

private lemma short_isog_hom {L : Type*} [Field L] [CharZero L]
    (W₁ W₂ : WeierstrassCurve L) (hW₁ : W₁.IsElliptic) (hW₂ : W₂.IsElliptic)
    (h1 : W₁.a₁ = 0 ∧ W₁.a₂ = 0 ∧ W₁.a₃ = 0)
    (h2 : W₂.a₁ = 0 ∧ W₂.a₂ = 0 ∧ W₂.a₃ = 0)
    (r c u : L) (hc : c ≠ 0) (hu : u ≠ 0)
    (ha4_1 : W₁.a₄ = c - 3 * r ^ 2) (ha6_1 : W₁.a₆ = 2 * r ^ 3 - r * c)
    (ha4_2 : u ^ 4 * W₂.a₄ = -4 * c - 3 * r ^ 2) (ha6_2 : u ^ 6 * W₂.a₆ = 2 * r ^ 3 - 8 * r * c) :
    ∃ f : W₁.toAffine.Point →+ W₂.toAffine.Point,
      f 0 = 0 ∧
      (∀ (y : L) (h : W₁.toAffine.Nonsingular r y),
        f (Point.some r y h) = 0) ∧
      (∀ (x y : L) (h : W₁.toAffine.Nonsingular x y), x ≠ r →
        ∃ h' : W₂.toAffine.Nonsingular
            (((x - r) + c / (x - r) + r) / u ^ 2)
            (y * (1 - c / (x - r) ^ 2) / u ^ 3),
          f (Point.some x y h) =
            Point.some _ _ h') := by
  have hW1_eq : ∀ x y : L, W₁.toAffine.Equation x y ↔
      y ^ 2 = (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + c * (x - r) := fun x y => by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.toAffine, h1.1, h1.2.1, h1.2.2, ha4_1, ha6_1]
    constructor <;> intro h <;> linear_combination h
  have hW2_eq : ∀ s Y : L, W₂.toAffine.Equation s Y ↔
      (u ^ 3 * Y) ^ 2 = (u ^ 2 * s - r) ^ 3 + 3 * r * (u ^ 2 * s - r) ^ 2 -
        4 * c * (u ^ 2 * s - r) - 12 * r * c := fun s Y => by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.toAffine, h2.1, h2.2.1, h2.2.2]
    constructor
    · intro h; linear_combination u ^ 6 * h + (u ^ 2 * s) * ha4_2 + ha6_2
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 6 hu)
      linear_combination h - (u ^ 2 * s) * ha4_2 - ha6_2
  have hns2 : ∀ {x y : L}, x ≠ r → W₁.toAffine.Equation x y →
      W₂.toAffine.Nonsingular (((x - r) + c / (x - r) + r) / u ^ 2)
        (y * (1 - c / (x - r) ^ 2) / u ^ 3) := fun {x y} hxr he => by
    have : W₂.toAffine.IsElliptic := hW₂
    refine Affine.equation_iff_nonsingular.mp ((hW2_eq _ _).mpr ?_)
    have hsub : x - r ≠ 0 := sub_ne_zero.mpr hxr
    have hX : u ^ 2 * (((x - r) + c / (x - r) + r) / u ^ 2) - r = (x - r) + c / (x - r) := by
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hu), add_sub_cancel_right]
    have hY : u ^ 3 * (y * (1 - c / (x - r) ^ 2) / u ^ 3) = y * (1 - c / (x - r) ^ 2) :=
      mul_div_cancel₀ _ (pow_ne_zero 3 hu)
    rw [hX, hY]
    have hv := velu2_eq hsub ((hW1_eq x y).mp he)
    linear_combination hv
  let toF : W₁.toAffine.Point → W₂.toAffine.Point := fun P => match P with
    | 0 => 0
    | Point.some x y h =>
      if hxr : x = r then 0
      else Point.some _ _ (hns2 hxr h.left)
  have hneg1 : ∀ x y : L, W₁.toAffine.negY x y = -y := fun x y => by
    simp [Affine.negY, h1.1, h1.2.2]
  have hneg2 : ∀ s Y : L, W₂.toAffine.negY s Y = -Y := fun s Y => by
    simp [Affine.negY, h2.1, h2.2.2]
  have hpz1 : (Point.zero : W₁.toAffine.Point) = 0 := rfl
  have hnegF : ∀ P, toF (-P) = -toF P := fun P => by
    cases P with
    | zero => rw [hpz1, neg_zero, neg_zero]
    | some x y h =>
      simp only [Point.neg_some, hneg1, toF]
      split_ifs with hxr
      · simp
      · rw [Point.neg_some, Point.some.injEq,
          hneg2]
        exact ⟨rfl, by ring⟩
  have hTr : W₁.toAffine.Nonsingular r 0 := by
    have : W₁.toAffine.IsElliptic := hW₁
    exact Affine.equation_iff_nonsingular.mp ((hW1_eq r 0).mpr (by ring))
  let Tr : W₁.toAffine.Point := Point.some r 0 hTr
  have hry0 : ∀ {y : L}, W₁.toAffine.Equation r y → y = 0 := fun {y} he =>
    sq_eq_zero_iff.mp (by linear_combination (hW1_eq r y).mp he)
  have hadd_Tr : ∀ P, toF (P + Tr) = toF P := fun P => by
    cases P with
    | zero => rw [hpz1, zero_add]; simp [toF, Tr]
    | some x y h =>
      by_cases hxr : x = r
      · subst hxr; have hy0 := hry0 h.left; subst hy0
        have he0 : (0 : L) = W₁.toAffine.negY x 0 := by rw [hneg1, neg_zero]
        change toF (Point.some x 0 h +
          Point.some x 0 hTr) = _
        rw [Point.add_of_Y_eq rfl he0]
        simp [toF]
      · have hsub : x - r ≠ 0 := sub_ne_zero.mpr hxr
        have he := (hW1_eq x y).mp h.left
        rw [show Tr = Point.some r 0 hTr from rfl,
          Point.add_of_X_ne hxr]
        have hsl : W₁.toAffine.slope x r y 0 = y / (x - r) := by
          rw [Affine.slope_of_X_ne hxr, sub_zero]
        have hx' : W₁.toAffine.addX x r (W₁.toAffine.slope x r y 0) = r + c / (x - r) := by
          simp only [Affine.addX, h1.1, h1.2.1, hsl]
          field_simp [hsub]; linear_combination he
        have hx'_ne : W₁.toAffine.addX x r (W₁.toAffine.slope x r y 0) ≠ r := by
          rw [hx']; intro hk; exact div_ne_zero hc hsub (by linear_combination hk)
        have hy' : W₁.toAffine.addY x r y (W₁.toAffine.slope x r y 0) =
            -y * c / (x - r) ^ 2 := by
          simp only [Affine.addY, Affine.negAddY, hneg1]
          rw [hx', hsl]; field_simp [hsub]; ring
        simp only [toF, dif_neg hxr, dif_neg hx'_ne, Point.some.injEq]
        rw [hx', hy']
        refine ⟨by field_simp [hsub, hc, hu]; ring, by field_simp [hsub, hc, hu]; ring⟩
  have htwo : (2 : L) ≠ 0 := two_ne_zero
  have hdbl : ∀ P, toF (P + P) = toF P + toF P := fun P => by
    cases P with
    | zero => rw [hpz1, add_zero]; exact (add_zero 0).symm
    | some x y h =>
      by_cases hxr : x = r
      · subst hxr; have hy0 := hry0 h.left; subst hy0
        have he0 : (0 : L) = W₁.toAffine.negY x 0 := by rw [hneg1, neg_zero]
        rw [Point.add_of_Y_eq rfl he0]
        simp [toF]
      · let t := x - r
        have ht : t ≠ 0 := sub_ne_zero.mpr hxr
        have he : y ^ 2 = t ^ 3 + 3 * r * t ^ 2 + c * t := (hW1_eq x y).mp h.left
        by_cases hy0 : y = 0
        · have hy1 : y = W₁.toAffine.negY x y := by rw [hneg1, hy0, neg_zero]
          have hY0 : y * (1 - c / t ^ 2) / u ^ 3 =
              W₂.toAffine.negY ((t + c / t + r) / u ^ 2) (y * (1 - c / t ^ 2) / u ^ 3) := by
            rw [hneg2, hy0]; ring
          rw [Point.add_of_Y_eq rfl hy1]
          simp only [toF, dif_neg hxr]
          exact (Point.add_of_Y_eq rfl hY0).symm
        · have hy1 : y ≠ W₁.toAffine.negY x y := by
            rw [hneg1]; intro hk; exact mul_ne_zero htwo hy0 (by linear_combination hk)
          have hsl1 : W₁.toAffine.slope x x y y = (3 * t ^ 2 + 6 * r * t + c) / (2 * y) := by
            rw [Affine.slope_of_Y_ne rfl hy1, hneg1]
            simp only [WeierstrassCurve.toAffine, ha4_1, h1.1, h1.2.1]
            congr 1 <;> [simp only [t]; skip] <;> ring
          have hx3_sub : W₁.toAffine.addX x x (W₁.toAffine.slope x x y y) - r =
              (t ^ 2 - c) ^ 2 / (4 * y ^ 2) := by
            rw [hsl1]
            simp only [Affine.addX, WeierstrassCurve.toAffine, h1.1, h1.2.1]
            have hx_eq : x = t + r := by simp [t]
            rw [hx_eq]; field_simp [htwo, hy0]; rw [he]; ring
          by_cases htc : t ^ 2 = c
          · have hx3r : W₁.toAffine.addX x x (W₁.toAffine.slope x x y y) = r := by
              apply sub_eq_zero.mp; rw [hx3_sub, htc]; simp
            have hY0 : y * (1 - c / t ^ 2) / u ^ 3 = 0 := by rw [htc, div_self hc, sub_self, mul_zero, zero_div]
            have hY1 : y * (1 - c / t ^ 2) / u ^ 3 =
                W₂.toAffine.negY ((t + c / t + r) / u ^ 2) (y * (1 - c / t ^ 2) / u ^ 3) := by
              rw [hneg2, hY0, neg_zero]
            rw [Point.add_of_Y_ne hy1]
            simp only [toF, dif_neg hxr, dif_pos hx3r]
            exact (Point.add_of_Y_eq rfl (by simpa only [t] using hY1)).symm
          · have htc_ne : t ^ 2 - c ≠ 0 := sub_ne_zero.mpr htc
            have h4 : (4 : L) ≠ 0 := by norm_num
            have hx3_ne : W₁.toAffine.addX x x (W₁.toAffine.slope x x y y) ≠ r := fun hk =>
              div_ne_zero (pow_ne_zero 2 htc_ne) (mul_ne_zero h4 (pow_ne_zero 2 hy0))
                (by rw [← hx3_sub, hk, sub_self])
            let s₁ := (t + c / t + r) / u ^ 2
            let Y₁ := y * (1 - c / t ^ 2) / u ^ 3
            have hY1_ne : Y₁ ≠ 0 := by
              have : 1 - c / t ^ 2 = (t ^ 2 - c) / t ^ 2 := one_sub_div (pow_ne_zero 2 ht)
              simp only [Y₁, this]
              exact div_ne_zero (mul_ne_zero hy0 (div_ne_zero htc_ne (pow_ne_zero 2 ht)))
                (pow_ne_zero 3 hu)
            have hY1' : Y₁ ≠ W₂.toAffine.negY s₁ Y₁ := by
              rw [hneg2]; intro hk; exact mul_ne_zero htwo hY1_ne (by linear_combination hk)
            rw [Point.add_of_Y_ne hy1]
            simp only [toF, dif_neg hxr, dif_neg hx3_ne]
            change _ = Point.some s₁ Y₁ _ +
              Point.some s₁ Y₁ _
            rw [Point.add_of_Y_ne hY1',
              Point.some.injEq]
            have hsl2 : W₂.toAffine.slope s₁ s₁ Y₁ Y₁ =
                (3 * (t ^ 2 + c) ^ 2 + 6 * r * t * (t ^ 2 + c) - 4 * c * t ^ 2) /
                  (2 * u * y * (t ^ 2 - c)) := by
              rw [Affine.slope_of_Y_ne rfl hY1', hneg2]
              simp only [WeierstrassCurve.toAffine, h2.1, h2.2.1]
              have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
              have ha4' : W₂.a₄ = (-4 * c - 3 * r ^ 2) / u ^ 4 := by
                rw [eq_div_iff hu4]; linear_combination ha4_2
              have h1c : 1 - c / t ^ 2 = (t ^ 2 - c) / t ^ 2 := one_sub_div (pow_ne_zero 2 ht)
              have h1t : t + c / t + r = (t ^ 2 + r * t + c) / t := by rw [eq_div_iff ht]; linear_combination div_mul_cancel₀ c ht
              rw [ha4']; simp only [s₁, Y₁, h1c, h1t, mul_zero, zero_mul, add_zero, sub_zero]
              exact (h_dbl_x_alg htwo (by norm_num) ht hy0 htc_ne hu he).1
            let t₃ := (t ^ 2 - c) ^ 2 / (4 * y ^ 2)
            have ht₃ : t₃ ≠ 0 := div_ne_zero (pow_ne_zero 2 htc_ne)
              (mul_ne_zero h4 (pow_ne_zero 2 hy0))
            have hXeq : (t₃ + c / t₃ + r) / u ^ 2 = W₂.toAffine.addX s₁ s₁
                (W₂.toAffine.slope s₁ s₁ Y₁ Y₁) := by
              rw [hsl2]
              simp only [Affine.addX, WeierstrassCurve.toAffine,
                h2.1, h2.2.1, s₁, t₃]
              have hct3 : c / ((t ^ 2 - c) ^ 2 / (4 * y ^ 2)) = 4 * c * y ^ 2 / (t ^ 2 - c) ^ 2 := by
                rw [div_div_eq_mul_div, ← mul_assoc, mul_comm c 4]
              have h1t : t + c / t + r = (t ^ 2 + r * t + c) / t := by rw [eq_div_iff ht]; linear_combination div_mul_cancel₀ c ht
              rw [hct3, h1t]
              have hgoal := (h_dbl_x_alg htwo h4 ht hy0 htc_ne hu he).2
              exact hgoal.trans (by ring)
            have hy3 : W₁.toAffine.addY x x y (W₁.toAffine.slope x x y y) =
                -((3 * t ^ 2 + 6 * r * t + c) / (2 * y) * (t₃ - t) + y) := by
              simp only [Affine.addY, Affine.negAddY, hneg1]
              have hsub3 : W₁.toAffine.addX x x (W₁.toAffine.slope x x y y) - x = t₃ - t := by
                simp only [t, t₃]; linear_combination hx3_sub
              rw [hsub3, hsl1]
            refine ⟨by rw [hx3_sub]; exact hXeq, ?_⟩
            rw [hy3]
            simp only [Affine.addY, Affine.negAddY, hneg2]
            have hax2 : W₂.toAffine.addX s₁ s₁ (W₂.toAffine.slope s₁ s₁ Y₁ Y₁) =
                (t₃ + c / t₃ + r) / u ^ 2 := hXeq.symm
            have hx3' : W₁.toAffine.addX x x (W₁.toAffine.slope x x y y) - r = t₃ := hx3_sub
            rw [hax2, hx3', hsl2]
            have hct3 : c / ((t ^ 2 - c) ^ 2 / (4 * y ^ 2)) = 4 * c * y ^ 2 / (t ^ 2 - c) ^ 2 := by
              rw [div_div_eq_mul_div, ← mul_assoc, mul_comm c 4]
            have h1c : 1 - c / t ^ 2 = (t ^ 2 - c) / t ^ 2 := one_sub_div (pow_ne_zero 2 ht)
            have h1t : t + c / t + r = (t ^ 2 + r * t + c) / t := by rw [eq_div_iff ht]; linear_combination div_mul_cancel₀ c ht
            have h1ct3 : 1 - c / t₃ ^ 2 =
                ((t ^ 2 - c) ^ 4 - 16 * c * (y ^ 2) ^ 2) / (t ^ 2 - c) ^ 4 := by
              dsimp only [t₃]; field_simp [h4, hy0, htc_ne]; ring
            rw [h1ct3]
            simp only [s₁, Y₁, t₃, hct3, h1c, h1t]
            have hre : -(((3 * t ^ 2 + 6 * r * t + c) / (2 * y) *
                ((t ^ 2 - c) ^ 2 / (4 * y ^ 2) - t) + y)) *
                (((t ^ 2 - c) ^ 4 - 16 * c * (y ^ 2) ^ 2) / (t ^ 2 - c) ^ 4) / u ^ 3 =
              -(((3 * t ^ 2 + 6 * r * t + c) / (2 * y) *
                ((t ^ 2 - c) ^ 2 / (4 * y ^ 2) - t) + y)) *
                ((t ^ 2 - c) ^ 4 - 16 * c * (y ^ 2) ^ 2) / ((t ^ 2 - c) ^ 4 * u ^ 3) := by
              rw [mul_div_assoc, div_div, ← mul_div_assoc]
            exact hre.trans (short_isog_dbl_y_eq t r c u y (y ^ 2) htwo h4 hy0 htc_ne ht hu rfl he)
  refine ⟨{ toFun := toF, map_zero' := rfl, map_add' := fun P Q => ?_ }, rfl,
    fun y h => by simp [toF], fun x y h hxr => ⟨hns2 hxr h.left, by simp [toF, dif_neg hxr]⟩⟩
  cases P with
  | zero => change toF (0 + Q) = 0 + toF Q; rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rw [hpz1, add_zero, show toF 0 = 0 from rfl, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases h1r : x₁ = r
      · subst h1r; have hy1 := hry0 h₁.left; subst hy1
        change toF (Tr + Point.some x₂ y₂ h₂) =
          toF Tr + toF (Point.some x₂ y₂ h₂)
        rw [add_comm Tr, hadd_Tr]; simp [toF, Tr]
      · by_cases h2r : x₂ = r
        · subst h2r; have hy2 := hry0 h₂.left; subst hy2
          change toF (Point.some x₁ y₁ h₁ + Tr) =
            toF (Point.some x₁ y₁ h₁) + toF Tr
          rw [hadd_Tr]; simp [toF, Tr]
        · let t₁ := x₁ - r
          let t₂ := x₂ - r
          have ht₁ : t₁ ≠ 0 := sub_ne_zero.mpr h1r
          have ht₂ : t₂ ≠ 0 := sub_ne_zero.mpr h2r
          have he₁ : y₁ ^ 2 = t₁ ^ 3 + 3 * r * t₁ ^ 2 + c * t₁ := (hW1_eq x₁ y₁).mp h₁.left
          have he₂ : y₂ ^ 2 = t₂ ^ 3 + 3 * r * t₂ ^ 2 + c * t₂ := (hW1_eq x₂ y₂).mp h₂.left
          by_cases hx : x₁ = x₂
          · subst hx
            have hy_cases : y₁ = y₂ ∨ y₁ = -y₂ := by
              have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he₁ - he₂
              exact (mul_eq_zero.mp this).elim (fun h => Or.inl (sub_eq_zero.mp h))
                (fun h => Or.inr (eq_neg_of_add_eq_zero_left h))
            rcases hy_cases with rfl | rfl
            · exact hdbl _
            · have : Point.some x₁ (-y₂) h₁ =
                  -Point.some x₁ y₂ h₂ := by
                rw [Point.neg_some, Point.some.injEq, hneg1]; exact ⟨rfl, rfl⟩
              rw [this, neg_add_cancel, hnegF, neg_add_cancel]
          · by_cases htc : t₁ * t₂ = c
            ·
              have hx2_eq : x₂ = r + c / t₁ := by
                rw [← htc, mul_div_cancel_left₀ _ ht₁]; simp [t₂]
              have hy2_sq : y₂ ^ 2 = (-y₁ * c / t₁ ^ 2) ^ 2 := by
                rw [he₂, show t₂ = c / t₁ by rw [← htc, mul_div_cancel_left₀ _ ht₁]]
                apply mul_right_cancel₀ (pow_ne_zero 4 ht₁)
                have d1 := div_mul_cancel₀ (c ^ 3) (pow_ne_zero 3 ht₁)
                have d2 := div_mul_cancel₀ (c ^ 2) (pow_ne_zero 2 ht₁)
                have d3 := div_mul_cancel₀ c ht₁
                have d4 := div_mul_cancel₀ ((-y₁ * c) ^ 2) (pow_ne_zero 4 ht₁)
                rw [div_pow, div_pow, div_pow, show (t₁ ^ 2) ^ 2 = t₁ ^ 4 by ring]
                linear_combination t₁ * d1 + 3 * r * t₁ ^ 2 * d2 + c * t₁ ^ 3 * d3 - d4 - c ^ 2 * he₁
              have hPTr : Point.some x₁ y₁ h₁ + Tr =
                  Point.some x₂ (-y₁ * c / t₁ ^ 2)
                    (by
                      have : W₁.toAffine.IsElliptic := hW₁
                      exact Affine.equation_iff_nonsingular.mp
                        ((hW1_eq _ _).mpr (by rw [← hy2_sq]; exact he₂))) := by
                rw [show Tr = Point.some r 0 hTr from rfl,
                  Point.add_of_X_ne h1r,
                  Point.some.injEq]
                have hsl : W₁.toAffine.slope x₁ r y₁ 0 = y₁ / t₁ := by
                  rw [Affine.slope_of_X_ne h1r, sub_zero]
                refine ⟨?_, ?_⟩
                · simp only [Affine.addX, h1.1, h1.2.1, hsl, hx2_eq]
                  field_simp [ht₁]; linear_combination he₁
                · simp only [Affine.addY, Affine.negAddY,
                    hneg1, hsl]
                  have hax : W₁.toAffine.addX x₁ r (y₁ / t₁) = r + c / t₁ := by
                    simp only [Affine.addX, h1.1, h1.2.1]
                    field_simp [ht₁]; linear_combination he₁
                  rw [hax]; simp only [t₁]; field_simp [ht₁]; ring
              have hy2_or : y₂ = -y₁ * c / t₁ ^ 2 ∨ y₂ = -(-y₁ * c / t₁ ^ 2) :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hy2_sq
              let P₁ := Point.some x₁ y₁ h₁
              let P₂ := Point.some x₂ y₂ h₂
              have hnegTr : -Tr = Tr := by
                dsimp only [Tr]; rw [Point.neg_some, Point.some.injEq, hneg1]
                exact ⟨rfl, neg_zero⟩
              rcases hy2_or with hy2e | hy2e
              · have hP2 : P₂ = P₁ + Tr := by
                  dsimp only [P₁, P₂]; rw [hPTr, Point.some.injEq]; exact ⟨rfl, hy2e⟩
                change toF (P₁ + P₂) = toF P₁ + toF P₂
                rw [hP2, ← add_assoc, hadd_Tr, hdbl, hadd_Tr]
              · have hP2 : P₂ = -P₁ + Tr := by
                  have : P₂ = -(P₁ + Tr) := by
                    dsimp only [P₁, P₂]; rw [hPTr, Point.neg_some, Point.some.injEq, hneg1]
                    exact ⟨rfl, hy2e⟩
                  rw [this, neg_add, hnegTr]
                change toF (P₁ + P₂) = toF P₁ + toF P₂
                rw [hP2, ← add_assoc, add_neg_cancel, zero_add, hadd_Tr, hnegF, add_neg_cancel]
                simp [toF, Tr]
            ·
              have htdiff : t₁ - t₂ ≠ 0 := fun hk => hx (by simp only [t₁, t₂] at hk; linear_combination hk)
              have htc_ne : t₁ * t₂ - c ≠ 0 := sub_ne_zero.mpr htc
              let s₁ := (t₁ + c / t₁ + r) / u ^ 2
              let s₂ := (t₂ + c / t₂ + r) / u ^ 2
              let Y₁ := y₁ * (1 - c / t₁ ^ 2) / u ^ 3
              let Y₂ := y₂ * (1 - c / t₂ ^ 2) / u ^ 3
              have hs_ne : s₁ ≠ s₂ := fun hk => by
                have : (t₁ - t₂) * (t₁ * t₂ - c) = 0 := by
                  simp only [s₁, s₂] at hk; field_simp [ht₁, ht₂, hu] at hk
                  linear_combination hk
                exact mul_ne_zero htdiff htc_ne this
              have hsl1 : W₁.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (t₁ - t₂) := by
                rw [Affine.slope_of_X_ne hx]; congr 1; simp [t₁, t₂]
              let t₃ := ((y₁ - y₂) / (t₁ - t₂)) ^ 2 - t₁ - t₂ - 3 * r
              have hx3_sub : W₁.toAffine.addX x₁ x₂ (W₁.toAffine.slope x₁ x₂ y₁ y₂) - r = t₃ := by
                simp only [Affine.addX, h1.1, h1.2.1, hsl1, t₃, t₁, t₂]; ring
              have ht₃_prod : t₁ * t₂ * t₃ * (t₁ - t₂) ^ 2 = (y₁ * t₂ - y₂ * t₁) ^ 2 := by
                simp only [t₃]; field_simp [htdiff]
                linear_combination t₂ * (t₁ - t₂) * he₁ - t₁ * (t₁ - t₂) * he₂
              have hyt_ne : y₁ * t₂ - y₂ * t₁ ≠ 0 := fun hk => by
                have : t₁ * t₂ * (t₁ - t₂) * (t₁ * t₂ - c) = 0 := by
                  have hsq : y₁ ^ 2 * t₂ ^ 2 - y₂ ^ 2 * t₁ ^ 2 = 0 := by
                    linear_combination (y₁ * t₂ + y₂ * t₁) * hk
                  rw [he₁, he₂] at hsq; linear_combination hsq
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht₁ ht₂) htdiff) htc_ne this
              have ht₃ : t₃ ≠ 0 := fun hk => by
                rw [hk, mul_zero, zero_mul] at ht₃_prod
                exact pow_ne_zero 2 hyt_ne ht₃_prod.symm
              have hx3_ne : W₁.toAffine.addX x₁ x₂ (W₁.toAffine.slope x₁ x₂ y₁ y₂) ≠ r :=
                fun hk => ht₃ (by rw [← hx3_sub, hk, sub_self])
              rw [Point.add_of_X_ne hx]
              simp only [toF, dif_neg h1r, dif_neg h2r, dif_neg hx3_ne]
              change _ = Point.some s₁ Y₁ _ +
                Point.some s₂ Y₂ _
              rw [Point.add_of_X_ne hs_ne,
                Point.some.injEq]

              let m := (y₁ - y₂) / (t₁ - t₂)
              let b := (y₂ * t₁ - y₁ * t₂) / (t₁ - t₂)
              have hb_ne : b ≠ 0 := div_ne_zero (by intro hk; exact hyt_ne (by linear_combination -hk)) htdiff
              have hy1_mb : y₁ = m * t₁ + b := by
                dsimp only [m, b]; rw [div_mul_eq_mul_div, ← add_div, eq_div_iff htdiff]; ring
              have hy2_mb : y₂ = m * t₂ + b := by
                dsimp only [m, b]; rw [div_mul_eq_mul_div, ← add_div, eq_div_iff htdiff]; ring
              have hv1 : t₁ + t₂ + t₃ = m ^ 2 - 3 * r := by simp only [t₃, m]; ring
              have hv3 : t₁ * t₂ * t₃ = b ^ 2 := by
                simp only [b]; field_simp [htdiff]; linear_combination ht₃_prod
              have hv2 : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = c - 2 * m * b := by
                have h1 : t₁ ^ 3 + (3 * r - m ^ 2) * t₁ ^ 2 + (c - 2 * m * b) * t₁ - b ^ 2 = 0 := by
                  linear_combination -he₁ + (y₁ + m * t₁ + b) * hy1_mb
                apply mul_left_cancel₀ ht₁
                linear_combination -h1 - t₁ ^ 2 * hv1 + hv3
              obtain ⟨hch1, hch2, hch3⟩ := h_chord_alg ht₁ ht₂ ht₃ hu hb_ne htdiff htc_ne
                hy1_mb hy2_mb hv1 hv2 hv3
              have hsl2 : W₂.toAffine.slope s₁ s₂ Y₁ Y₂ = (m - c / b) / u :=
                (Affine.slope_of_X_ne hs_ne).trans hch1
              have hXeq : (t₃ + c / t₃ + r) / u ^ 2 =
                  W₂.toAffine.addX s₁ s₂ (W₂.toAffine.slope s₁ s₂ Y₁ Y₂) := by
                simp only [Affine.addX, h2.1, h2.2.1, zero_mul, add_zero, sub_zero, hsl2]
                exact hch2
              refine ⟨by rw [hx3_sub]; exact hXeq, ?_⟩
              simp only [Affine.addY, Affine.negAddY, hneg1, hneg2]
              rw [← hXeq, hsl1, hsl2]
              have hxd : W₁.toAffine.addX x₁ x₂ ((y₁ - y₂) / (t₁ - t₂)) - x₁ = t₃ - t₁ := by
                rw [← hsl1]; dsimp only [t₁]; linear_combination hx3_sub
              rw [hxd, ← hsl1, hx3_sub, hsl1]; exact hch3

private lemma isogMap_exists (L : Type*) [Field L] [Algebra QGauss L] :
    ∃ f : (curveE0.toAffine.baseChange L).Point →+ (curveE1.toAffine.baseChange L).Point,
      f 0 = 0 ∧
      (∀ (y : L) (h : (curveE0.toAffine.baseChange L).Nonsingular 1 y),
        f (Point.some 1 y h) = 0) ∧
      (∀ (x y : L) (h : (curveE0.toAffine.baseChange L).Nonsingular x y) (_ : x ≠ 1),
        ∃ h' : (curveE1.toAffine.baseChange L).Nonsingular
          (((x - 1) + 2 / (x - 1) + 1) / 1 ^ 2) (y * (1 - 2 / (x - 1) ^ 2) / 1 ^ 3),
          f (Point.some x y h) =
            Point.some _ _ h') :=
  let _ : CharZero L := charZero_of_qgauss L
  short_isog_hom (curveE0.baseChange L) (curveE1.baseChange L)
    ⟨by change IsUnit (curveE0.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact isElliptic_E0.isUnit.map _⟩
    ⟨by change IsUnit (curveE1.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact isElliptic_E1.isUnit.map _⟩
    ⟨by simp [curveE0], by simp [curveE0], by simp [curveE0]⟩
    ⟨by simp [curveE1], by simp [curveE1], by simp [curveE1]⟩
    1 2 1 two_ne_zero one_ne_zero
    (by change algebraMap QGauss L (-1) = _; rw [map_neg, map_one]; norm_num)
    (by change algebraMap QGauss L 0 = _; rw [map_zero]; norm_num)
    (by change 1 ^ 4 * algebraMap QGauss L (-11) = _; rw [map_neg, map_ofNat]; norm_num)
    (by change 1 ^ 6 * algebraMap QGauss L (-14) = _; rw [map_neg, map_ofNat]; norm_num)

private noncomputable def isogMap (L : Type*) [Field L] [Algebra QGauss L] :
    (curveE0.toAffine.baseChange L).Point →+ (curveE1.toAffine.baseChange L).Point :=
  (isogMap_exists L).choose

private lemma isogMap_one_zero (L : Type*) [Field L] [Algebra QGauss L] (y : L)
    (h : (curveE0.toAffine.baseChange L).Nonsingular 1 y) :
    isogMap L (Point.some 1 y h) = 0 :=
  (isogMap_exists L).choose_spec.2.1 y h

private lemma isogMap_of_ne (L : Type*) [Field L] [Algebra QGauss L] {x y : L}
    (h : (curveE0.toAffine.baseChange L).Nonsingular x y) (hx : x ≠ 1) :
    ∃ h' : (curveE1.toAffine.baseChange L).Nonsingular
        ((x ^ 2 - x + 2) / (x - 1)) (y * (x ^ 2 - 2 * x - 1) / (x - 1) ^ 2),
      isogMap L (Point.some x y h) =
        Point.some _ _ h' := by
  obtain ⟨h', heq⟩ := (isogMap_exists L).choose_spec.2.2 x y h hx
  have hs : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have e1 : ((x - 1) + 2 / (x - 1) + 1) / 1 ^ 2 = (x ^ 2 - x + 2) / (x - 1) := by
    field_simp [hs]; ring
  have e2 : y * (1 - 2 / (x - 1) ^ 2) / 1 ^ 3 = y * (x ^ 2 - 2 * x - 1) / (x - 1) ^ 2 := by
    field_simp [hs]; ring
  refine ⟨e1 ▸ e2 ▸ h', heq.trans ?_⟩
  rw [Point.some.injEq]; exact ⟨e1, e2⟩

private lemma isogMap_natural {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [Algebra QGauss L₁] [Algebra QGauss L₂] (σ : L₁ →ₐ[QGauss] L₂)
    (P : (curveE0.toAffine.baseChange L₁).Point) :
    isogMap L₂ (Point.map (R := QGauss) (S := QGauss) σ P) =
      Point.map (R := QGauss) (S := QGauss) σ (isogMap L₁ P) := by
  cases P with
  | zero =>
    change isogMap L₂ (Point.map σ 0) =
      Point.map σ (isogMap L₁ 0)
    simp
  | some x y h =>
    by_cases hx : x = 1
    · subst hx
      simp [Point.map_some, isogMap_one_zero]
    · have hσx : σ x ≠ 1 := fun hk => hx (σ.injective (by simpa using hk))
      obtain ⟨_, e1⟩ := isogMap_of_ne L₁ h hx
      rw [Point.map_some]
      obtain ⟨_, e2⟩ := isogMap_of_ne L₂ _ hσx
      rw [e1, e2, Point.map_some,
        Point.some.injEq]
      simp [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat]

private lemma dualIsogMap_exists (L : Type*) [Field L] [Algebra QGauss L] :
    ∃ f : (curveE1.toAffine.baseChange L).Point →+ (curveE0.toAffine.baseChange L).Point,
      f 0 = 0 ∧
      (∀ (y : L) (h : (curveE1.toAffine.baseChange L).Nonsingular (-2) y),
        f (Point.some (-2) y h) = 0) ∧
      (∀ (x y : L) (h : (curveE1.toAffine.baseChange L).Nonsingular x y) (_ : x ≠ -2),
        ∃ h' : (curveE0.toAffine.baseChange L).Nonsingular
          (((x - -2) + 1 / (x - -2) + -2) / 2 ^ 2) (y * (1 - 1 / (x - -2) ^ 2) / 2 ^ 3),
          f (Point.some x y h) =
            Point.some _ _ h') :=
  let _ : CharZero L := charZero_of_qgauss L
  short_isog_hom (curveE1.baseChange L) (curveE0.baseChange L)
    ⟨by change IsUnit (curveE1.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact isElliptic_E1.isUnit.map _⟩
    ⟨by change IsUnit (curveE0.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact isElliptic_E0.isUnit.map _⟩
    ⟨by simp [curveE1], by simp [curveE1], by simp [curveE1]⟩
    ⟨by simp [curveE0], by simp [curveE0], by simp [curveE0]⟩
    (-2) 1 2 one_ne_zero two_ne_zero
    (by change algebraMap QGauss L (-11) = _; rw [map_neg, map_ofNat]; norm_num)
    (by change algebraMap QGauss L (-14) = _; rw [map_neg, map_ofNat]; norm_num)
    (by change 2 ^ 4 * algebraMap QGauss L (-1) = _; rw [map_neg, map_one]; norm_num)
    (by change 2 ^ 6 * algebraMap QGauss L 0 = _; rw [map_zero]; norm_num)

private noncomputable def dualIsogMap (L : Type*) [Field L] [Algebra QGauss L] :
    (curveE1.toAffine.baseChange L).Point →+ (curveE0.toAffine.baseChange L).Point :=
  (dualIsogMap_exists L).choose

private lemma dualIsogMap_neg_two (L : Type*) [Field L] [Algebra QGauss L] (Y : L)
    (h : (curveE1.toAffine.baseChange L).Nonsingular (-2) Y) :
    dualIsogMap L (Point.some (-2) Y h) = 0 :=
  (dualIsogMap_exists L).choose_spec.2.1 Y h

private lemma dualIsogMap_of_ne (L : Type*) [Field L] [Algebra QGauss L] {s Y : L}
    (h : (curveE1.toAffine.baseChange L).Nonsingular s Y) (hs : s ≠ -2) :
    ∃ h' : (curveE0.toAffine.baseChange L).Nonsingular
        ((s + 1) ^ 2 / (4 * (s + 2))) (Y * (s + 1) * (s + 3) / (8 * (s + 2) ^ 2)),
      dualIsogMap L (Point.some s Y h) =
        Point.some _ _ h' := by
  let _ : CharZero L := charZero_of_qgauss L
  obtain ⟨h', heq⟩ := (dualIsogMap_exists L).choose_spec.2.2 s Y h hs
  have hsub : s + 2 ≠ 0 := fun hk => hs (by linear_combination hk)
  have hsub' : s - -2 ≠ 0 := sub_ne_zero.mpr hs
  have e1 : ((s - -2) + 1 / (s - -2) + -2) / 2 ^ 2 = (s + 1) ^ 2 / (4 * (s + 2)) := by
    field_simp [hsub, hsub']; ring
  have e2 : Y * (1 - 1 / (s - -2) ^ 2) / 2 ^ 3 = Y * (s + 1) * (s + 3) / (8 * (s + 2) ^ 2) := by
    field_simp [hsub, hsub']; ring
  refine ⟨e1 ▸ e2 ▸ h', heq.trans ?_⟩
  rw [Point.some.injEq]; exact ⟨e1, e2⟩

private lemma dualIsogMap_natural {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [Algebra QGauss L₁] [Algebra QGauss L₂] (σ : L₁ →ₐ[QGauss] L₂)
    (P : (curveE1.toAffine.baseChange L₁).Point) :
    dualIsogMap L₂ (Point.map (R := QGauss) (S := QGauss) σ P) =
      Point.map (R := QGauss) (S := QGauss) σ (dualIsogMap L₁ P) := by
  cases P with
  | zero =>
    change dualIsogMap L₂ (Point.map σ 0) =
      Point.map σ (dualIsogMap L₁ 0)
    simp
  | some s Y h =>
    by_cases hs : s = -2
    · subst hs
      have h2m : σ (-2) = -2 := by rw [map_neg, map_ofNat]
      rw [Point.map_some]
      simp only [h2m, dualIsogMap_neg_two, map_zero]
    · have hσs : σ s ≠ -2 := fun hk => hs (σ.injective (by rw [map_neg, map_ofNat]; exact hk))
      obtain ⟨_, e1⟩ := dualIsogMap_of_ne L₁ h hs
      rw [Point.map_some]
      obtain ⟨_, e2⟩ := dualIsogMap_of_ne L₂ _ hσs
      rw [e1, e2, Point.map_some,
        Point.some.injEq]
      simp [map_div₀, map_add, map_mul, map_pow, map_ofNat]

private lemma dualIsog_comp_isog (L : Type*) [Field L] [Algebra QGauss L]
    (P : (curveE0.toAffine.baseChange L).Point) :
    dualIsogMap L (isogMap L P) = P + P := by
  have : CharZero L := charZero_of_qgauss L
  have hneg : ∀ x y : L, (curveE0.toAffine.baseChange L).negY x y = -y := fun x y => by
    simp [Affine.negY, curveE0]
  cases P with
  | zero => change dualIsogMap L (isogMap L 0) = 0 + 0; simp
  | some x y h =>
    have he : y ^ 2 = x ^ 3 - x := by
      have := (Affine.equation_iff x y).mp h.left
      simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE0,
        map_zero, map_neg, map_one] at this
      linear_combination this
    by_cases hx1 : x = 1
    · subst hx1
      have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [he]; ring)
      subst hy0
      rw [isogMap_one_zero, map_zero,
        Point.add_of_Y_eq rfl (by rw [hneg, neg_zero])]
    · obtain ⟨h', e1⟩ := isogMap_of_ne L h hx1
      rw [e1]
      have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      by_cases hs2 : (x ^ 2 - x + 2) / (x - 1) = -2
      · have hxf : x * (x + 1) = 0 := by rw [div_eq_iff hsub] at hs2; linear_combination hs2
        have hy0 : y = 0 := sq_eq_zero_iff.mp (by linear_combination he + (x - 1) * hxf)
        subst hy0
        have h2eq : Point.some ((x ^ 2 - x + 2) / (x - 1))
            (0 * (x ^ 2 - 2 * x - 1) / (x - 1) ^ 2) h' =
            Point.some (-2) 0 (by simpa [hs2] using h') := by
          simp [hs2]
        rw [h2eq, dualIsogMap_neg_two,
          Point.add_of_Y_eq rfl (by rw [hneg, neg_zero])]
      · have hy0 : y ≠ 0 := fun hk => hs2 (by
          rw [hk, zero_pow two_ne_zero] at he
          have : x * (x + 1) = 0 := mul_right_cancel₀ hsub (by linear_combination -he)
          rw [div_eq_iff hsub]; linear_combination this)
        have hxx1 : x * (x + 1) ≠ 0 := fun hk => hs2 (by rw [div_eq_iff hsub]; linear_combination hk)
        obtain ⟨h'', e2⟩ := dualIsogMap_of_ne L h' hs2
        have hy' : y ≠ (curveE0.toAffine.baseChange L).negY x y := by
          rw [hneg]; intro hk; exact mul_ne_zero two_ne_zero hy0 (by linear_combination hk)
        rw [e2, Point.add_of_Y_ne hy',
          Point.some.injEq]
        have hsl : (curveE0.toAffine.baseChange L).slope x x y y = (3 * x ^ 2 - 1) / (2 * y) := by
          rw [Affine.slope_of_Y_ne rfl hy', hneg]
          simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄,
            curveE0, map_zero, map_neg, map_one]
          congr 1 <;> ring
        have hax : (curveE0.toAffine.baseChange L).addX x x ((3 * x ^ 2 - 1) / (2 * y)) =
            (x ^ 2 + 1) ^ 2 / (4 * y ^ 2) := by
          simp only [Affine.addX, WeierstrassCurve.toAffine,
            WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            curveE0, map_zero]
          field_simp [hy0]; rw [he]; ring
        have h4 : (4 : L) ≠ 0 := by norm_num
        have h8 : (8 : L) ≠ 0 := by norm_num
        have hs1 : (x ^ 2 - x + 2) / (x - 1) + 1 = (x ^ 2 + 1) / (x - 1) := by rw [div_add_one hsub]; congr 1; ring
        have hs2' : (x ^ 2 - x + 2) / (x - 1) + 2 = x * (x + 1) / (x - 1) := by rw [div_add' _ _ _ hsub]; congr 1; ring
        have hs3 : (x ^ 2 - x + 2) / (x - 1) + 3 = (x ^ 2 + 2 * x - 1) / (x - 1) := by rw [div_add' _ _ _ hsub]; congr 1; ring
        rw [hsl]
        refine ⟨?_, ?_⟩
        · rw [hax, hs1, hs2']
          have hx0 : x ≠ 0 := left_ne_zero_of_mul hxx1
          have hx1 : x + 1 ≠ 0 := right_ne_zero_of_mul hxx1
          field_simp [hsub, hy0, hx0, hx1, h4]; rw [he]; ring
        · simp only [Affine.addY, Affine.negAddY, hneg, hax]
          have hy2_eq : (x - 1) ^ 2 * (x * (x + 1)) ^ 2 = (y ^ 2) ^ 2 := by
            calc (x - 1) ^ 2 * (x * (x + 1)) ^ 2 = (x ^ 3 - x) ^ 2 := by ring
              _ = (y ^ 2) ^ 2 := by rw [he]
          have hL : y * (x ^ 2 - 2 * x - 1) / (x - 1) ^ 2 * ((x ^ 2 + 1) / (x - 1)) *
              ((x ^ 2 + 2 * x - 1) / (x - 1)) / (8 * (x * (x + 1) / (x - 1)) ^ 2) =
              y * ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1)) /
                (8 * (y ^ 2) ^ 2) := by
            rw [← hy2_eq]; field_simp [hsub, hxx1, h8]
          have hR : -((3 * x ^ 2 - 1) / (2 * y) * ((x ^ 2 + 1) ^ 2 / (4 * y ^ 2) - x) + y) =
              -(y * ((3 * x ^ 2 - 1) * ((x ^ 2 + 1) ^ 2 - 4 * x * y ^ 2) + 8 * (y ^ 2) ^ 2)) /
                (8 * (y ^ 2) ^ 2) := by
            field_simp [hy0, h4, h8]; ring
          rw [hs1, hs2', hs3, hL, hR]; congr 1
          have hpy : ∀ z : L, z = x ^ 3 - x →
              (x ^ 2 - 2 * x - 1) * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1) =
              -((3 * x ^ 2 - 1) * ((x ^ 2 + 1) ^ 2 - 4 * x * z) + 8 * z ^ 2) :=
            fun z hz => by subst hz; ring
          linear_combination y * hpy (y ^ 2) he

private lemma isog_comp_dualIsog (L : Type*) [Field L] [Algebra QGauss L]
    (Q : (curveE1.toAffine.baseChange L).Point) :
    isogMap L (dualIsogMap L Q) = Q + Q := by
  have : CharZero L := charZero_of_qgauss L
  have hneg : ∀ s Y : L, (curveE1.toAffine.baseChange L).negY s Y = -Y := fun s Y => by
    simp [Affine.negY, curveE1]
  cases Q with
  | zero => change isogMap L (dualIsogMap L 0) = 0 + 0; simp
  | some s Y h =>
    have he : Y ^ 2 = s ^ 3 - 11 * s - 14 := by
      have := (Affine.equation_iff s Y).mp h.left
      simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE1,
        map_zero, map_neg, map_ofNat] at this
      linear_combination this
    by_cases hs2 : s = -2
    · subst hs2
      have hY0 : Y = 0 := sq_eq_zero_iff.mp (by rw [he]; ring)
      subst hY0
      rw [dualIsogMap_neg_two, map_zero,
        Point.add_of_Y_eq rfl (by rw [hneg, neg_zero])]
    · obtain ⟨h', e1⟩ := dualIsogMap_of_ne L h hs2
      rw [e1]
      have hsub : s + 2 ≠ 0 := fun hk => hs2 (by linear_combination hk)
      by_cases hx1 : (s + 1) ^ 2 / (4 * (s + 2)) = 1
      · have hsf : s ^ 2 - 2 * s - 7 = 0 := by rw [div_eq_iff (mul_ne_zero (by norm_num) hsub)] at hx1; linear_combination hx1
        have hY0 : Y = 0 := sq_eq_zero_iff.mp (by linear_combination he + (s + 2) * hsf)
        subst hY0
        have h1eq : Point.some ((s + 1) ^ 2 / (4 * (s + 2)))
            (0 * (s + 1) * (s + 3) / (8 * (s + 2) ^ 2)) h' =
            Point.some 1 0 (by simpa [hx1] using h') := by
          simp [hx1]
        rw [h1eq, isogMap_one_zero,
          Point.add_of_Y_eq rfl (by rw [hneg, neg_zero])]
      · have hY0 : Y ≠ 0 := fun hk => hx1 (by
          rw [hk, zero_pow two_ne_zero] at he
          have : s ^ 2 - 2 * s - 7 = 0 := mul_left_cancel₀ hsub (by linear_combination -he)
          rw [div_eq_iff (mul_ne_zero (by norm_num) hsub)]; linear_combination this)
        have hsf : s ^ 2 - 2 * s - 7 ≠ 0 := fun hk => hx1 (by rw [div_eq_iff (mul_ne_zero (by norm_num) hsub)]; linear_combination hk)
        obtain ⟨h'', e2⟩ := isogMap_of_ne L h' hx1
        have hY' : Y ≠ (curveE1.toAffine.baseChange L).negY s Y := by
          rw [hneg]; intro hk; exact mul_ne_zero two_ne_zero hY0 (by linear_combination hk)
        rw [e2, Point.add_of_Y_ne hY',
          Point.some.injEq]
        have hsl : (curveE1.toAffine.baseChange L).slope s s Y Y = (3 * s ^ 2 - 11) / (2 * Y) := by
          rw [Affine.slope_of_Y_ne rfl hY', hneg]
          simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄,
            curveE1, map_zero, map_neg, map_ofNat]
          congr 1 <;> ring
        have hax : (curveE1.toAffine.baseChange L).addX s s ((3 * s ^ 2 - 11) / (2 * Y)) =
            (s ^ 4 + 22 * s ^ 2 + 112 * s + 121) / (4 * Y ^ 2) := by
          simp only [Affine.addX, WeierstrassCurve.toAffine,
            WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            curveE1, map_zero]
          field_simp [hY0]; rw [he]; ring
        have h4 : (4 : L) ≠ 0 := by norm_num
        have h8 : (8 : L) ≠ 0 := by norm_num
        have hxn : (s + 1) ^ 2 / (4 * (s + 2)) = (s + 1) ^ 2 / (4 * (s + 2)) := rfl
        have hxs : (s + 1) ^ 2 / (4 * (s + 2)) - 1 = (s ^ 2 - 2 * s - 7) / (4 * (s + 2)) := by
          field_simp [hsub, h4]; ring
        have hxnum1 : ((s + 1) ^ 2 / (4 * (s + 2))) ^ 2 - (s + 1) ^ 2 / (4 * (s + 2)) + 2 =
            ((s + 1) ^ 4 - 4 * (s + 2) * (s + 1) ^ 2 + 32 * (s + 2) ^ 2) / (16 * (s + 2) ^ 2) := by
          field_simp [hsub, h4]; ring
        have hxnum2 : ((s + 1) ^ 2 / (4 * (s + 2))) ^ 2 - 2 * ((s + 1) ^ 2 / (4 * (s + 2))) - 1 =
            ((s + 1) ^ 4 - 8 * (s + 2) * (s + 1) ^ 2 - 16 * (s + 2) ^ 2) / (16 * (s + 2) ^ 2) := by
          field_simp [hsub, h4]; ring
        have h16 : (16 : L) ≠ 0 := by norm_num
        rw [hsl]
        refine ⟨?_, ?_⟩
        · rw [hax, hxnum1, hxs]
          have hd1 : 16 * (s + 2) ^ 2 ≠ 0 := mul_ne_zero h16 (pow_ne_zero 2 hsub)
          have hd3 : 4 * Y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hY0)
          rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
            div_eq_div_iff (mul_ne_zero hd1 hsf) hd3, he]; ring
        · simp only [Affine.addY, Affine.negAddY, hneg, hax]
          have hY2_eq : (s + 2) ^ 2 * (s ^ 2 - 2 * s - 7) ^ 2 = (Y ^ 2) ^ 2 := by
            calc (s + 2) ^ 2 * (s ^ 2 - 2 * s - 7) ^ 2 = (s ^ 3 - 11 * s - 14) ^ 2 := by ring
              _ = (Y ^ 2) ^ 2 := by rw [he]
          have hL : Y * (s + 1) * (s + 3) / (8 * (s + 2) ^ 2) *
              (((s + 1) ^ 4 - 8 * (s + 2) * (s + 1) ^ 2 - 16 * (s + 2) ^ 2) / (16 * (s + 2) ^ 2)) /
              ((s ^ 2 - 2 * s - 7) / (4 * (s + 2))) ^ 2 =
              Y * ((s + 1) * (s + 3) *
                ((s + 1) ^ 4 - 8 * (s + 2) * (s + 1) ^ 2 - 16 * (s + 2) ^ 2)) /
                (8 * (Y ^ 2) ^ 2) := by
            rw [← hY2_eq]; field_simp [hsub, hsf, h4, h8, h16]; ring
          have hR : -((3 * s ^ 2 - 11) / (2 * Y) *
              ((s ^ 4 + 22 * s ^ 2 + 112 * s + 121) / (4 * Y ^ 2) - s) + Y) =
              -(Y * ((3 * s ^ 2 - 11) *
                (s ^ 4 + 22 * s ^ 2 + 112 * s + 121 - 4 * s * Y ^ 2) + 8 * (Y ^ 2) ^ 2)) /
                (8 * (Y ^ 2) ^ 2) := by
            field_simp [hY0, h4, h8]; ring
          rw [hxnum2, hxs, hL, hR]; congr 1
          have hpY : ∀ z : L, z = s ^ 3 - 11 * s - 14 →
              (s + 1) * (s + 3) * ((s + 1) ^ 4 - 8 * (s + 2) * (s + 1) ^ 2 - 16 * (s + 2) ^ 2) =
              -((3 * s ^ 2 - 11) * (s ^ 4 + 22 * s ^ 2 + 112 * s + 121 - 4 * s * z) + 8 * z ^ 2) :=
            fun z hz => by subst hz; ring
          linear_combination Y * hpY (Y ^ 2) he

private noncomputable def psi1R : PowerSeries (cSub curveW) :=
  let E0R : WeierstrassCurve (cSub curveW) := ⟨0, 0, 0, -1, 0⟩
  let v0 : PowerSeries (cSub curveW) :=
    PowerSeries.mk fun n => pCf (n + 1) (wW E0R)
  pX * (1 - v0) * (1 - v0 + 2 * v0 ^ 2) * gInv (2 * v0 + v0 ^ 2)

private noncomputable def psi2R : PowerSeries (cSub curveW) :=
  let iR : cSub curveW := ⟨iG, iG_mem_coeffSubring_W⟩
  let E1R : WeierstrassCurve (cSub curveW) := ⟨0, 0, 0, -11, -14⟩
  let w1 : PowerSeries (cSub curveW) := wW E1R
  (pX - pC iR * w1) *
    gInv (-(pC iR * pX + w1))

private noncomputable def extraEndSeriesR : PowerSeries (cSub curveW) :=
  let iR : cSub curveW := ⟨iG, iG_mem_coeffSubring_W⟩
  let psi : PowerSeries (cSub curveW) := pSb psi1R psi2R
  pSb (pC iR * seriesInv psi) psi

private lemma isogMap_formalPt {σ : Type*} [Fintype σ]
    (u : MvPowerSeries σ QGauss) (hu0 : mCC u = 0) (hu : u ≠ 0) :
    let psi1K : PowerSeries QGauss := pMp (cSub curveW).subtype psi1R
    ∃ (hu10 : mCC (pSb u psi1K) = 0)
      (hu1 : (pSb u psi1K : MvPowerSeries σ QGauss) ≠ 0),
      isogMap _ (fPt curveE0 isElliptic_E0 hu0 hu) =
        fPt curveE1 isElliptic_E1 hu10 hu1 := by
  let R := cSub curveW
  let E0R : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  let v0 : PowerSeries R := PowerSeries.mk fun n => pCf (n + 1) (wW E0R)
  have hv0_cc : pCC v0 = 0 := by
    rw [← pCf0, PowerSeries.coeff_mk]
    exact cf_wW_lt3 E0R (by omega)
  let psi1K : PowerSeries QGauss := pMp R.subtype psi1R
  have hpsi1K_cc : pCC psi1K = 0 := by
    rw [← pCf0, PowerSeries.coeff_map,
      pCf0]
    simp [psi1R, v0, E0R, hv0_cc]
  let M := MvPowerSeries σ QGauss
  let L := FractionRing M
  let ι := algebraMap M L
  have hinj := frInj M L
  let wu : M := pSb u (wW curveE0)
  let v0K : PowerSeries QGauss := pMp R.subtype v0
  have hv0K_cc : pCC v0K = 0 := by
    rw [← pCf0, PowerSeries.coeff_map,
      pCf0, hv0_cc, map_zero]
  have hv0K_mul : pX * v0K = wW curveE0 := by
    ext n; cases n with
    | zero => simp [cf_wW_lt3 curveE0 (show 0 < 3 by omega)]
    | succ m =>
      rw [pCfSX]
      change pCf m (pMp R.subtype v0) = _
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← PowerSeries.coeff_map, map_weierstrassW]
      exact congr_arg (fun C => pCf (m + 1) (wW C)) (by ext <;> rfl)
  let vu : M := pSb u v0K
  have hvu0 : mCC vu = 0 := cc_sub0 hu0 hv0K_cc
  have huvu : u * vu = wu := by
    have := congr_arg (pSb u) hv0K_mul
    rwa [subst_map_mul hu0, PowerSeries.subst_X (hasSubst_of_cc hu0)] at this
  have hweq0 : wu = u ^ 3 - u * wu ^ 2 := by
    have h := sub_wW_eq curveE0 hu0
    change wu = u ^ 3 + _ * u * wu + _ * u ^ 2 * wu + _ * wu ^ 2 + _ * u * wu ^ 2 +
      _ * wu ^ 3 at h
    simp only [curveE0, map_zero, map_neg, map_one] at h; linear_combination h
  let dinv : M := pSb u (gInv (2 * v0K + v0K ^ 2))
  have hd_mul : (1 - 2 * vu - vu ^ 2) * dinv = 1 := by
    have h := congr_arg (pSb u)
      (geomInvOneSub_mul (u := 2 * v0K + v0K ^ 2) (by simp [hv0K_cc, sq]))
    rw [subst_map_mul hu0, subst_map_sub hu0, subst_map_one hu0, subst_map_add hu0,
      subst_map_mul hu0, subst_map_pow hu0] at h
    have h2 : pSb u (2 : PowerSeries QGauss) = 2 := by
      simpa only [map_ofNat] using subst_map_C hu0 (2 : QGauss)
    rw [h2] at h; linear_combination h
  have hdinv_ne : dinv ≠ 0 := fun hk => zero_ne_one (by rw [hk, mul_zero] at hd_mul; exact hd_mul)
  have h1vu_ne : 1 - vu ≠ 0 := fun hk => (one_ne_zero (α := QGauss)) (by
    have := congr_arg mCC hk; simp [hvu0] at this)
  have hqvu_ne : 1 - vu + 2 * vu ^ 2 ≠ 0 := fun hk => (one_ne_zero (α := QGauss)) (by
    have := congr_arg mCC hk; simp [hvu0, sq] at this)
  have hu1_eq : pSb u psi1K =
      u * (1 - vu) * (1 - vu + 2 * vu ^ 2) * dinv := by
    have hp1 : psi1K = pX * (1 - v0K) * (1 - v0K + 2 * v0K ^ 2) *
        gInv (2 * v0K + v0K ^ 2) := by
      simp only [psi1K, psi1R, map_mul, map_sub, map_add, map_one, map_pow, map_ofNat,
        PowerSeries.map_X, map_geomInvOneSub, v0K, v0, E0R]
    rw [hp1]
    simp only [subst_map_mul hu0, subst_map_sub hu0, subst_map_add hu0, subst_map_one hu0,
      subst_map_pow hu0, PowerSeries.subst_X (hasSubst_of_cc hu0), vu, dinv]
    have h2 : pSb u (2 : PowerSeries QGauss) = 2 := by
      simpa only [map_ofNat] using subst_map_C hu0 (2 : QGauss)
    rw [h2]
  let u1 : M := pSb u psi1K
  have hu10 : mCC u1 = 0 := cc_sub0 hu0 hpsi1K_cc
  have hu1 : u1 ≠ 0 := by
    change pSb u psi1K ≠ 0; rw [hu1_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu h1vu_ne) hqvu_ne) hdinv_ne
  refine ⟨hu10, hu1, ?_⟩
  let w1u : M := wu * (1 - vu) ^ 2 * dinv
  have hw1u_eq : w1u = pSb u1 (wW curveE1) := by
    have hfix : w1u = u1 ^ 3 - 11 * u1 * w1u ^ 2 - 14 * w1u ^ 3 := by
      have hveq : vu = u ^ 2 - u ^ 2 * vu ^ 2 :=
        mul_left_cancel₀ hu (by linear_combination huvu + hweq0 + u * (u * vu + wu) * huvu)
      have hd_ne : 1 - 2 * vu - vu ^ 2 ≠ 0 := fun hk =>
        zero_ne_one (by rw [hk, zero_mul] at hd_mul; exact hd_mul)
      apply mul_right_cancel₀ (pow_ne_zero 3 hd_ne)
      have h1d : dinv * (1 - 2 * vu - vu ^ 2) = 1 := by rw [mul_comm]; exact hd_mul
      have hB : u1 * (1 - 2 * vu - vu ^ 2) = u * (1 - vu) * (1 - vu + 2 * vu ^ 2) := by
        change pSb u psi1K * _ = _; rw [hu1_eq, mul_assoc, h1d, mul_one]
      have hC : w1u * (1 - 2 * vu - vu ^ 2) = u * vu * (1 - vu) ^ 2 := by
        simp only [w1u, ← huvu, mul_assoc, h1d, mul_one]
      have hA : w1u * (1 - 2 * vu - vu ^ 2) ^ 3 =
          (w1u * (1 - 2 * vu - vu ^ 2)) * (1 - 2 * vu - vu ^ 2) ^ 2 := by ring
      have hR : (u1 ^ 3 - 11 * u1 * w1u ^ 2 - 14 * w1u ^ 3) * (1 - 2 * vu - vu ^ 2) ^ 3 =
          (u1 * (1 - 2 * vu - vu ^ 2)) ^ 3 -
            11 * (u1 * (1 - 2 * vu - vu ^ 2)) * (w1u * (1 - 2 * vu - vu ^ 2)) ^ 2 -
            14 * (w1u * (1 - 2 * vu - vu ^ 2)) ^ 3 := by ring
      rw [hA, hR, hB, hC]
      linear_combination u * (1 - vu) ^ 2 * (1 - 2 * vu - vu ^ 2) ^ 2 * hveq
    have hwu0 := cc_sub0 hu0 (cc_wW curveE0)
    refine weierstrassW_mv_unique curveE1 hu10 (by dsimp only [w1u]; rw [map_mul, map_mul, hwu0, zero_mul, zero_mul]) ?_
    simp only [curveE1, map_zero, map_neg, map_ofNat]; linear_combination hfix
  have hwu_ne : ι wu ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm))
    (sub_wW_ne0 hu0 hu curveE0)
  have hx_ne1 : ι u / ι wu ≠ 1 := fun hk => h1vu_ne <| mul_left_cancel₀ hu <| hinj <| by
    have h1 : ι u = ι (u * vu) := by rw [huvu]; exact (div_eq_one_iff_eq hwu_ne).mp hk
    rw [map_mul] at h1; rw [map_mul, map_sub, map_one, mul_zero, map_zero]
    linear_combination h1
  simp only [fPt]
  obtain ⟨_, heq⟩ := isogMap_of_ne L _ hx_ne1
  rw [heq, Point.some.injEq, ← hw1u_eq]
  have hu_ne : ι u ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) hu
  have h1vu_ι : ι (1 - vu) ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) h1vu_ne
  have hdinv_ι : ι dinv ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) hdinv_ne
  have hd_ι' : (1 - 2 * ι vu - ι vu ^ 2) * ι dinv = 1 := by
    simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat] using congr_arg ι hd_mul
  have hu1_ι : ι u1 = ι u * (1 - ι vu) * (1 - ι vu + 2 * ι vu ^ 2) * ι dinv := by
    simpa only [u1, map_mul, map_sub, map_add, map_one, map_pow, map_ofNat] using
      congr_arg ι hu1_eq
  have hw1u_ι : ι w1u = ι u * ι vu * (1 - ι vu) ^ 2 * ι dinv := by
    simp only [w1u, ← huvu, map_mul, map_sub, map_one, map_pow]
  have hwu_ι : ι wu = ι u * ι vu := by simp [← huvu]
  have hvu_ne : ι vu ≠ 0 := right_ne_zero_of_mul (by rwa [← hwu_ι])
  have h1vu_ne' : 1 - ι vu ≠ 0 := by rwa [map_sub, map_one] at h1vu_ι
  have hxu : ι u / (ι u * ι vu) = 1 / ι vu := by
    rw [div_eq_div_iff (mul_ne_zero hu_ne hvu_ne) hvu_ne]; ring
  have hsub1 : 1 / ι vu - 1 = (1 - ι vu) / ι vu := div_sub_one hvu_ne
  have hden_r : ι u * ι vu * (1 - ι vu) ^ 2 * ι dinv ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu_ne hvu_ne) (pow_ne_zero 2 h1vu_ne')) hdinv_ι
  have hv2 : (ι vu)⁻¹ ^ 2 * ι vu ^ 2 = 1 := by
    rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 hvu_ne)
  have hv3 : (ι vu)⁻¹ * ι vu ^ 2 = ι vu := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hvu_ne, one_mul]
  have hnum0 : (1 / ι vu) ^ 2 - 1 / ι vu + 2 = (1 - ι vu + 2 * ι vu ^ 2) / ι vu ^ 2 := by
    rw [one_div, eq_div_iff (pow_ne_zero 2 hvu_ne)]; linear_combination hv2 - hv3
  have hnum1 : (1 / ι vu) ^ 2 - 2 * (1 / ι vu) - 1 = (1 - 2 * ι vu - ι vu ^ 2) / ι vu ^ 2 := by
    rw [one_div, eq_div_iff (pow_ne_zero 2 hvu_ne)]; linear_combination hv2 - 2 * hv3
  refine ⟨?_, ?_⟩
  · rw [hu1_ι, hw1u_ι, hwu_ι, hxu, hsub1, hnum0,
      div_eq_div_iff (div_ne_zero h1vu_ne' hvu_ne) hden_r]
    apply mul_right_cancel₀ (pow_ne_zero 2 hvu_ne)
    have c1 : (1 - ι vu + 2 * ι vu ^ 2) / ι vu ^ 2 * ι vu ^ 2 = 1 - ι vu + 2 * ι vu ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hvu_ne)
    have c2 : (1 - ι vu) / ι vu * ι vu = 1 - ι vu := div_mul_cancel₀ _ hvu_ne
    linear_combination (ι u * ι vu * (1 - ι vu) ^ 2 * ι dinv) * c1 -
      (ι u * (1 - ι vu) * (1 - ι vu + 2 * ι vu ^ 2) * ι dinv) * ι vu * c2
  · rw [hw1u_ι, hwu_ι, hxu, hsub1, hnum1, div_pow,
      div_eq_div_iff (div_ne_zero (pow_ne_zero 2 h1vu_ne') (pow_ne_zero 2 hvu_ne)) hden_r]
    have t1 : -1 / (ι u * ι vu) * (ι u * ι vu) = -1 :=
      div_mul_cancel₀ _ (mul_ne_zero hu_ne hvu_ne)
    calc -1 / (ι u * ι vu) * ((1 - 2 * ι vu - ι vu ^ 2) / ι vu ^ 2) *
          (ι u * ι vu * (1 - ι vu) ^ 2 * ι dinv)
        = (-1 / (ι u * ι vu) * (ι u * ι vu)) * ((1 - 2 * ι vu - ι vu ^ 2) * ι dinv) *
          ((1 - ι vu) ^ 2 / ι vu ^ 2) := by ring
      _ = -1 * ((1 - ι vu) ^ 2 / ι vu ^ 2) := by rw [t1, hd_ι']; ring

private lemma isoW_formalPt {σ : Type*} [Fintype σ]
    (u : MvPowerSeries σ QGauss) (hu0 : mCC u = 0) (hu : u ≠ 0) :
    let psi2K : PowerSeries QGauss := pMp (cSub curveW).subtype psi2R
    ∃ (hu20 : mCC (pSb u psi2K) = 0)
      (hu2 : (pSb u psi2K : MvPowerSeries σ QGauss) ≠ 0),
      isoWEquiv _ (fPt curveE1 isElliptic_E1 hu0 hu) =
        fPt curveW isElliptic_W hu20 hu2 := by
  let R := cSub curveW
  let iR : R := ⟨iG, iG_mem_coeffSubring_W⟩
  let E1R : WeierstrassCurve R := ⟨0, 0, 0, -11, -14⟩
  let psi2K : PowerSeries QGauss := pMp R.subtype psi2R
  have hpsi2K_cc : pCC psi2K = 0 := by
    rw [← pCf0, PowerSeries.coeff_map,
      pCf0]
    simp [psi2R, cc_wW]
  let M := MvPowerSeries σ QGauss
  let L := FractionRing M
  let ι := algebraMap M L
  have hinj := frInj M L
  have hC : ∀ c : QGauss, ι (mC c) = algebraMap QGauss L c := fun _ => rfl
  let wu : M := pSb u (wW curveE1)
  have hwu0 : mCC wu = 0 :=
    cc_sub0 hu0 (cc_wW curveE1)
  let D : M := 1 + mC iG * u + wu
  let dinv : M := pSb (-(mC iG * u + wu))
    (gInv (pX : PowerSeries QGauss))
  have hd_sub0 : mCC (-(mC iG * u + wu)) = 0 := by
    simp [hu0, hwu0]
  have hd_mul : D * dinv = 1 := by
    have h := congr_arg (pSb (-(mC iG * u + wu)))
      (geomInvOneSub_mul (u := (pX : PowerSeries QGauss)) (by simp))
    rw [subst_map_mul hd_sub0, subst_map_sub hd_sub0, subst_map_one hd_sub0,
      PowerSeries.subst_X (hasSubst_of_cc hd_sub0)] at h
    dsimp only [D, dinv] at h ⊢; linear_combination h
  have hd_ne : D ≠ 0 := fun hk => zero_ne_one (by rw [hk, zero_mul] at hd_mul; exact hd_mul)
  have hdinv_ne : dinv ≠ 0 := fun hk => zero_ne_one (by rw [hk, mul_zero] at hd_mul; exact hd_mul)
  have hu2_eq : pSb u psi2K = (u - mC iG * wu) * dinv := by
    have hw1K : pMp R.subtype (wW E1R) = wW curveE1 :=
      map_weierstrassW R.subtype E1R
    have hiRK : R.subtype iR = iG := rfl
    have hp2 : psi2K = (pX - pC iG * wW curveE1) *
        gInv (-(pC iG * pX + wW curveE1)) := by
      dsimp only [psi2K, psi2R]
      simp only [map_mul, map_sub, map_neg, map_add, PowerSeries.map_X,
        PowerSeries.map_C, map_geomInvOneSub]
      rw [hw1K]; rfl
    have hgd : pSb u
        (gInv (-(pC iG * pX + wW curveE1))) = dinv := by
      have hg1 := congr_arg (pSb u)
        (geomInvOneSub_mul (u := -(pC iG * pX + wW curveE1))
          (by simp [cc_wW]))
      rw [subst_map_mul hu0, subst_map_sub hu0, subst_map_one hu0, subst_map_neg hu0,
        subst_map_add hu0, subst_map_mul hu0, subst_map_C hu0,
        PowerSeries.subst_X (hasSubst_of_cc hu0)] at hg1
      have hg2 : D * pSb u
          (gInv (-(pC iG * pX + wW curveE1))) = 1 := by
        dsimp only [D, wu] at hg1 ⊢; linear_combination hg1
      exact mul_left_cancel₀ hd_ne (hg2.trans hd_mul.symm)
    rw [hp2, subst_map_mul hu0, subst_map_sub hu0, subst_map_mul hu0, subst_map_C hu0,
      PowerSeries.subst_X (hasSubst_of_cc hu0), hgd]
  have hnum_ne : u - mC iG * wu ≠ 0 := fun hk => by
    have hwfac : wu = u ^ 3 * pSb u (weierstrassWUnit curveE1) := by
      change pSb u (wW curveE1) = _
      conv_lhs => rw [weierstrassW_eq_X_pow_three_mul curveE1]
      rw [subst_map_mul hu0, subst_map_pow hu0, PowerSeries.subst_X (hasSubst_of_cc hu0)]
    have hfac : u * (1 - mC iG * u ^ 2 *
        pSb u (weierstrassWUnit curveE1)) = 0 := by
      rw [hwfac] at hk; linear_combination hk
    rcases mul_eq_zero.mp hfac with h | h
    · exact hu h
    · have := congr_arg mCC h; simp [hu0, sq] at this
  let u2 : M := pSb u psi2K
  have hu20 : mCC u2 = 0 := cc_sub0 hu0 hpsi2K_cc
  have hu2 : u2 ≠ 0 := by
    change pSb u psi2K ≠ 0; rw [hu2_eq]; exact mul_ne_zero hnum_ne hdinv_ne
  refine ⟨hu20, hu2, ?_⟩
  let w2u : M := wu * dinv
  have hw2u_eq : w2u = pSb u2 (wW curveW) := by
    refine weierstrassW_mv_unique curveW hu20 (by dsimp only [w2u]; rw [map_mul, hwu0, zero_mul]) ?_
    have hweq1 : wu = u ^ 3 - 11 * u * wu ^ 2 - 14 * wu ^ 3 := by
      have h := sub_wW_eq curveE1 hu0
      change wu = u ^ 3 + _ * u * wu + _ * u ^ 2 * wu + _ * wu ^ 2 + _ * u * wu ^ 2 +
        _ * wu ^ 3 at h
      simp only [curveE1, map_zero, map_neg, map_ofNat] at h; linear_combination h
    have hiC : (mC iG : M) ^ 2 = -1 := by
      rw [← map_pow, iG_sq, map_neg, map_one]
    have ha1 : (mC curveW.a₁ : M) = 2 * mC iG := by
      rw [show curveW.a₁ = 2 * iG from QGauss.ext (by simp [curveW]) (by simp [curveW]),
        map_mul, map_ofNat]
    have ha2 : (mC curveW.a₂ : M) = 1 + 3 * mC iG := by
      rw [show curveW.a₂ = 1 + 3 * iG from QGauss.ext (by simp [curveW]) (by simp [curveW]),
        map_add, map_one, map_mul, map_ofNat]
    have ha3 : (mC curveW.a₃ : M) = 0 := map_zero _
    have ha4 : (mC curveW.a₄ : M) = -14 := by
      rw [show curveW.a₄ = -14 from rfl, map_neg, map_ofNat]
    have ha6 : (mC curveW.a₆ : M) = -14 - 12 * mC iG := by
      rw [show curveW.a₆ = -14 - 12 * iG from QGauss.ext (by simp [curveW]) (by simp [curveW]),
        map_sub, map_neg, map_mul, map_ofNat]; rfl
    rw [ha1, ha2, ha3, ha4, ha6]
    have h1d : dinv * D = 1 := by rw [mul_comm]; exact hd_mul
    apply mul_right_cancel₀ (pow_ne_zero 3 hd_ne)
    have hB : u2 * D = u - mC iG * wu := by
      change pSb u psi2K * D = _; rw [hu2_eq, mul_assoc, h1d, mul_one]
    have hC' : w2u * D = wu := by dsimp only [w2u]; rw [mul_assoc, h1d, mul_one]
    have hL : w2u * D ^ 3 = wu * D ^ 2 := by
      calc w2u * D ^ 3 = (w2u * D) * D ^ 2 := by ring
        _ = wu * D ^ 2 := by rw [hC']
    have hR : (u2 ^ 3 + 2 * mC iG * u2 * w2u +
          (1 + 3 * mC iG) * u2 ^ 2 * w2u + 0 * w2u ^ 2 +
          (-14) * u2 * w2u ^ 2 + (-14 - 12 * mC iG) * w2u ^ 3) * D ^ 3 =
        (u2 * D) ^ 3 + 2 * mC iG * (u2 * D) * (w2u * D) * D +
          (1 + 3 * mC iG) * (u2 * D) ^ 2 * (w2u * D) -
          14 * (u2 * D) * (w2u * D) ^ 2 +
          (-14 - 12 * mC iG) * (w2u * D) ^ 3 := by ring
    rw [hL, hR, hB, hC']; dsimp only [D]
    linear_combination hweq1 +
      wu * (-u ^ 2 + 3 * u * wu + 2 * wu + wu ^ 2 +
        mC iG * (2 * u * wu - 2 * wu ^ 2)) * hiC
  simp only [fPt, isoWEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Point.some.injEq]
  change _ = ι u2 / ι (pSb u2 (wW curveW)) ∧
    _ = -1 / ι (pSb u2 (wW curveW))
  rw [← hw2u_eq]
  have hwu_ne : ι wu ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm))
    (sub_wW_ne0 hu0 hu curveE1)
  have hdinv_ι : ι dinv ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) hdinv_ne
  have hj : (algebraMap QGauss L iG) ^ 2 = -1 := by rw [← map_pow, iG_sq, map_neg, map_one]
  have hd_ι : (1 + algebraMap QGauss L iG * ι u + ι wu) * ι dinv = 1 := by
    simpa only [D, map_mul, map_add, map_one, hC] using congr_arg ι hd_mul
  have hw2i : ι w2u = ι wu * ι dinv := map_mul ι wu dinv
  refine ⟨?_, ?_⟩
  · have hu2i : ι u2 = (ι u - algebraMap QGauss L iG * ι wu) * ι dinv := by
      simpa only [u2, map_mul, map_sub, hC] using congr_arg ι hu2_eq
    rw [hu2i, hw2i, eq_div_iff (mul_ne_zero hwu_ne hdinv_ι)]
    have t : ι u / ι wu * ι wu = ι u := div_mul_cancel₀ _ hwu_ne
    linear_combination ι dinv * t
  · rw [hw2i, eq_div_iff (mul_ne_zero hwu_ne hdinv_ι)]
    have t1 : -1 / ι wu * ι wu = -1 := div_mul_cancel₀ _ hwu_ne
    have t2 : ι u / ι wu * ι wu = ι u := div_mul_cancel₀ _ hwu_ne
    linear_combination ι dinv * t1 - algebraMap QGauss L iG * ι dinv * t2 - hd_ι +
      ι wu * ι dinv * hj

private lemma pt_add_congr {L : Type*} [Field L] {W' : Affine L}
    (d1 d2 : DecidableEq L) (P Q : W'.Point) :
    @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ W' d1).toAdd) P Q =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ W' d2).toAdd) P Q := by
  cases Subsingleton.elim d1 d2; rfl

private lemma pt_map_add {L : Type*} [Field L] {W' : Affine L}
    {d1 d2 : DecidableEq L}
    (f : @AddMonoidHom W'.Point W'.Point
      (@Point.instAddZeroClass L _ W' d1).toAddZero
      (@Point.instAddZeroClass L _ W' d1).toAddZero)
    (P Q : W'.Point) :
    f (@HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ W' d2).toAdd) P Q) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ W' d2).toAdd) (f P) (f Q) := by
  cases Subsingleton.elim d1 d2; exact f.map_add' P Q

private lemma ps_subst_X_self {K : Type*} [CommRing K] (f : PowerSeries K) :
    (pSb (pX : PowerSeries K) f : PowerSeries K) = f := by
  ext n
  change mCf _ (pSb (pX : PowerSeries K) f) = _
  rw [coeff_subst_eq_sum pCCX, Finset.sum_eq_single n]
  · change pCf n f * pCf n (pX ^ n) = _
    simp [PowerSeries.coeff_X_pow]
  · intro k _ hkn
    change pCf k f * pCf n (pX ^ k) = 0
    simp [PowerSeries.coeff_X_pow, hkn.symm]
  · simp

private lemma wW_ne0 {K : Type*} [CommRing K] [Nontrivial K]
    (W : WeierstrassCurve K) : wW W ≠ 0 :=
  fun h => (one_ne_zero (α := K)) (by simpa [h] using (coeff_three_weierstrassW W).symm)

private lemma pt_ae_add {L : Type*} [Field L] {W1 W2 : Affine L} {d1 d2 : DecidableEq L}
    (f : @AddEquiv W1.Point W2.Point (@Point.instAdd L _ _ d1) (@Point.instAdd L _ _ d1))
    (P Q : W1.Point) :
    f (@HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAdd L _ _ d2)) P Q) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAdd L _ _ d2)) (f P) (f Q) := by
  cases Subsingleton.elim d1 d2; exact f.map_add' P Q

private lemma pt_ah_add {L : Type*} [Field L] {W1 W2 : Affine L} {d1 d2 : DecidableEq L}
    (f : @AddMonoidHom W1.Point W2.Point (@Point.instAddZeroClass L _ _ d1).toAddZero
      (@Point.instAddZeroClass L _ _ d1).toAddZero)
    (P Q : W1.Point) :
    f (@HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ _ d2).toAdd) P Q) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ _ d2).toAdd) (f P) (f Q) := by
  cases Subsingleton.elim d1 d2; exact f.map_add' P Q

private lemma hinj_of_c1 (f : PowerSeries QGauss) (hf0 : pCC f = 0) (hc1 : pCf 1 f = 1) :
    Function.Injective (MvPowerSeries.substAlgHom (R := QGauss) (mhs_pair
      (cc_sub0 (show mCC (mX (R := QGauss) (0 : Fin 2)) = 0 by simp) hf0)
      (cc_sub0 (show mCC (mX (R := QGauss) (1 : Fin 2)) = 0 by simp) hf0))) := by
  have hfinv0 := constantCoeff_seriesInv hf0 hc1
  have hzj : ∀ j : Fin 2, mCC (mX (R := QGauss) j) = 0 := fun _ => by simp
  have hhs' := mhs_pair (cc_sub0 (hzj 0) hfinv0) (cc_sub0 (hzj 1) hfinv0)
  have hbr : ∀ j : Fin 2, mSb (R := QGauss) ![pSb (mX 0) (seriesInv f), pSb (mX 1) (seriesInv f)]
      (pSb (mX j) f) = mX j := fun j =>
    (MvPowerSeries.subst_comp_subst_apply (R := QGauss)
      (PowerSeries.HasSubst.const (hasSubst_of_cc (hzj j))) hhs' f).trans
      ((congr_arg (fun v : MvPowerSeries (Fin 2) QGauss => pSb v f)
        (show _ = pSb (mX j) (seriesInv f) by
          have := MvPowerSeries.subst_X (R := QGauss) hhs' j; fin_cases j <;> exact this)).trans
        ((PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hfinv0)
          (hasSubst_of_cc (hzj j)) f).symm.trans
          ((congr_arg (pSb (mX j)) (subst_seriesInv_right hf0 hc1)).trans
            (PowerSeries.subst_X (hasSubst_of_cc (hzj j))))))
  exact subst_pair_inj_of_equiv (cc_sub0 (hzj 0) hf0) (cc_sub0 (hzj 1) hf0)
    ![pSb (mX 0) (seriesInv f), pSb (mX 1) (seriesInv f)]
    (fun j => by fin_cases j <;> exact cc_sub0 (by simp) hfinv0) (hbr 0) (hbr 1)

private lemma hhom_i_E0 :
    let iX : PowerSeries QGauss := pC iG * pX
    pSb (FGL curveE0) iX = mSb ![pSb (mX 0) iX, pSb (mX 1) iX] (FGL curveE0) := by
  have hcm_pt : ∀ (u : MvPowerSeries (Fin 2) QGauss) (hu0 : mCC u = 0) (hu : u ≠ 0),
      ∃ (hui0 : mCC (mC iG * u) = 0) (hui : mC iG * u ≠ 0),
        -(cmIMap _ (fPt curveE0 isElliptic_E0 hu0 hu)) =
          fPt curveE0 isElliptic_E0 hui0 hui := fun u hu0 hu => by
    let M := MvPowerSeries (Fin 2) QGauss
    let L := FractionRing M
    let ι := algebraMap M L
    have hinj := frInj M L
    have hi_ne : (mC iG : M) ≠ 0 := fun hk =>
      (by intro h; have := congr_arg QGauss.im h; norm_num at this : iG ≠ 0)
        (by simpa using congr_arg mCC hk)
    have hiC : (mC iG : M) ^ 2 = -1 := by rw [← map_pow, iG_sq, map_neg, map_one]
    let ui : M := mC iG * u
    have hui0 : mCC ui = 0 := by simp [ui, hu0]
    refine ⟨hui0, mul_ne_zero hi_ne hu, ?_⟩
    let wu : M := pSb u (wW curveE0)
    have hwi : -mC iG * wu = pSb ui (wW curveE0) := by
      refine weierstrassW_mv_unique curveE0 hui0 (by simp [wu, cc_sub0 hu0 (cc_wW _)]) ?_
      have hweq0 : wu = u ^ 3 - u * wu ^ 2 := by
        have h := sub_wW_eq curveE0 hu0
        change wu = u ^ 3 + _ * u * wu + _ * u ^ 2 * wu + _ * wu ^ 2 + _ * u * wu ^ 2 +
          _ * wu ^ 3 at h
        simp only [curveE0, map_zero, map_neg, map_one] at h; linear_combination h
      simp only [curveE0, map_zero, map_neg, map_one, ui]
      linear_combination -mC iG * hweq0 - mC iG * (u ^ 3 - u * wu ^ 2) * hiC
    simp only [fPt, cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.neg_some, Point.some.injEq]
    have hneg0 : (curveE0.toAffine.baseChange L).negY (-(ι u / ι wu))
        (-(algebraMap QGauss L iG) * (-1 / ι wu)) = algebraMap QGauss L iG * (-1 / ι wu) := by
      simp [Affine.negY, curveE0]; ring
    rw [hneg0]
    change -(ι u / ι wu) = ι ui / ι (pSb ui (wW curveE0)) ∧
      algebraMap QGauss L iG * (-1 / ι wu) = -1 / ι (pSb ui (wW curveE0))
    rw [← hwi]
    have hwu_ne : ι wu ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm))
      (sub_wW_ne0 hu0 hu curveE0)
    have hj_ne : algebraMap QGauss L iG ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) hi_ne
    have hj : (algebraMap QGauss L iG) ^ 2 = -1 := by rw [← map_pow, iG_sq, map_neg, map_one]
    rw [show ι ui = algebraMap QGauss L iG * ι u from map_mul ι (mC iG) u,
      show ι (-mC iG * wu) = -(algebraMap QGauss L iG) * ι wu by rw [map_mul, map_neg]; rfl]
    have hnw : -(algebraMap QGauss L iG) * ι wu ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hj_ne) hwu_ne
    exact ⟨by rw [eq_div_iff hnw]; linear_combination algebraMap QGauss L iG *
        div_mul_cancel₀ (ι u) hwu_ne,
      by rw [eq_div_iff hnw]; linear_combination -(algebraMap QGauss L iG) ^ 2 *
        div_mul_cancel₀ (-1 : L) hwu_ne + hj⟩
  let iX : PowerSeries QGauss := pC iG * pX
  have hiX_cc : pCC iX = 0 := by simp [iX]
  have hz0 : mCC (mX (R := QGauss) (0 : Fin 2)) = 0 := by simp
  have hz1 : mCC (mX (R := QGauss) (1 : Fin 2)) = 0 := by simp
  have hz0_ne : (mX (0 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
  have hz1_ne : (mX (1 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
  have hsub_i : ∀ (u : MvPowerSeries (Fin 2) QGauss) (hu0 : mCC u = 0),
      pSb u iX = mC iG * u := fun u hu0 => by
    simp only [iX, subst_map_mul hu0, subst_map_C hu0, PowerSeries.subst_X (hasSubst_of_cc hu0)]
  obtain ⟨_, _, p0⟩ := hcm_pt _ hz0 hz0_ne
  obtain ⟨_, _, p1⟩ := hcm_pt _ hz1 hz1_ne
  obtain ⟨_, _, pF⟩ := hcm_pt _ (cc_fgl curveE0) (fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [hc] using (cf_sg_fgl curveE0 0).symm))
  have hadd := formalPt_add_of_indep curveE0 isElliptic_E0
    (cc_sub0 hz0 hiX_cc) (cc_sub0 hz1 hiX_cc) (by
      have hcij : mC (-iG) * (mC iG : MvPowerSeries (Fin 2) QGauss) = 1 := by
        rw [← map_mul, neg_mul, ← sq, iG_sq, neg_neg, map_one]
      have hhs' := mhs_pair
        (show mCC (mC (-iG) * mX (0 : Fin 2)) = 0 by simp)
        (show mCC (mC (-iG) * mX (1 : Fin 2)) = 0 by simp)
      let σ' := MvPowerSeries.substAlgHom (R := QGauss) hhs'
      have hsub' : ∀ (j : Fin 2) (hj : mCC (mX (R := QGauss) j) = 0),
          mSb ![mC (-iG) * mX 0, mC (-iG) * mX 1] (pSb (mX j) iX) = mX j := fun j hj => by
        rw [hsub_i _ hj, ← congr_fun (MvPowerSeries.coe_substAlgHom (R := QGauss) hhs') _]
        change σ' (mC iG * mX j) = mX j
        rw [map_mul, show σ' (mC iG) = mC iG from σ'.commutes iG,
          MvPowerSeries.substAlgHom_X hhs' j]
        have hxj : ![mC (-iG) * mX 0, mC (-iG) * mX 1] j = mC (-iG) * mX j := by
          fin_cases j <;> rfl
        rw [hxj, ← mul_assoc, mul_comm (mC iG), hcij, one_mul]
      exact subst_pair_inj_of_equiv (cc_sub0 hz0 hiX_cc) (cc_sub0 hz1 hiX_cc)
        ![mC (-iG) * mX 0, mC (-iG) * mX 1] (fun j => by fin_cases j <;> simp)
        (hsub' 0 hz0) (hsub' 1 hz1))
  let fC := cmIMap (FractionRing (MvPowerSeries (Fin 2) QGauss))
  let q0 := fPt curveE0 isElliptic_E0 hz0 hz0_ne
  let q1 := fPt curveE0 isElliptic_E0 hz1 hz1_ne
  have hma : -(fC (q0 + q1)) = -(fC q0) + -(fC q1) := by
    rw [pt_ah_add fC q0 q1, neg_add]
  have hp0 := hma.symm.trans (congr_arg (fun P => -(fC P)) (formalPt_add_pair curveE0 isElliptic_E0))
  have hp := ((congr_arg₂ (· + ·) p0.symm p1.symm).trans (hp0.trans pF)).symm.trans
    (by simpa only [hsub_i _ hz0, hsub_i _ hz1] using hadd)
  change pSb (FGL curveE0) iX = mSb ![pSb (mX 0) iX, pSb (mX 1) iX] (FGL curveE0)
  simp only [hsub_i _ hz0, hsub_i _ hz1, hsub_i _ (cc_fgl curveE0)]
  exact formalPt_eq_of_x_div_y curveE0 isElliptic_E0 _ _ _ _ hp

private lemma psi1R_spec :
    pCC psi1R = 0 ∧ pCf 1 psi1R = 1 := by
  let E0R : WeierstrassCurve (cSub curveW) := ⟨0, 0, 0, -1, 0⟩
  let v0 : PowerSeries (cSub curveW) := PowerSeries.mk fun n => pCf (n + 1) (wW E0R)
  have hv0 : pCC v0 = 0 := by rw [← pCf0, PowerSeries.coeff_mk]; exact cf_wW_lt3 E0R (by omega)
  have hfac : psi1R = pX * ((1 - v0) * (1 - v0 + 2 * v0 ^ 2) * gInv (2 * v0 + v0 ^ 2)) := by
    dsimp only [psi1R, v0, E0R]; ring
  exact ⟨by rw [hfac, map_mul, pCCX, zero_mul],
    by rw [hfac, pCfSX, pCf0]; simp [hv0, sq, cc_gInv]⟩

private lemma psi2R_spec :
    pCC psi2R = 0 ∧ pCf 1 psi2R = 1 := by
  let iR : cSub curveW := ⟨iG, iG_mem_coeffSubring_W⟩
  let E1R : WeierstrassCurve (cSub curveW) := ⟨0, 0, 0, -11, -14⟩
  let w1 : PowerSeries (cSub curveW) := wW E1R
  have hw0 : pCC w1 = 0 := cc_wW E1R
  have hw1 : pCf 1 w1 = 0 := cf_wW_lt3 E1R (by omega)
  change pCC ((pX - pC iR * w1) * gInv (-(pC iR * pX + w1))) = 0 ∧
    pCf 1 ((pX - pC iR * w1) * gInv (-(pC iR * pX + w1))) = 1
  refine ⟨by simp [hw0], ?_⟩
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, 0)]
  · rw [map_sub, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul, hw1, mul_zero, sub_zero,
      one_mul, pCf0, cc_gInv]
  · intro p hp hne
    have hs : p.1 + p.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 = 0 := by by_contra h; exact hne (Prod.ext (by omega) (by omega))
    rw [hp1, pCf0]; simp [hw0]
  · simp

private lemma hhom1_E0E1 :
    pSb (FGL curveE0) (pMp (cSub curveW).subtype psi1R) =
      mSb ![pSb (mX 0) (pMp (cSub curveW).subtype psi1R),
        pSb (mX 1) (pMp (cSub curveW).subtype psi1R)] (FGL curveE1) := by
  let psi1K := pMp (cSub curveW).subtype psi1R
  have h1cc : pCC psi1K = 0 := by rw [← pCf0, PowerSeries.coeff_map, pCf0, psi1R_spec.1, map_zero]
  have hc1 : pCf 1 psi1K = 1 := by simp [psi1K, PowerSeries.coeff_map, psi1R_spec.2]
  have hz0 : mCC (mX (R := QGauss) (0 : Fin 2)) = 0 := by simp
  have hz1 : mCC (mX (R := QGauss) (1 : Fin 2)) = 0 := by simp
  have hz0_ne : (mX (0 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
  have hz1_ne : (mX (1 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
  obtain ⟨_, _, p0⟩ := isogMap_formalPt _ hz0 hz0_ne
  obtain ⟨_, _, p1⟩ := isogMap_formalPt _ hz1 hz1_ne
  obtain ⟨_, _, pF⟩ := isogMap_formalPt _ (cc_fgl curveE0) (fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [hc] using (cf_sg_fgl curveE0 0).symm))
  have hadd := formalPt_add_of_indep curveE1 isElliptic_E1
    (cc_sub0 hz0 h1cc) (cc_sub0 hz1 h1cc) (hinj_of_c1 psi1K h1cc hc1)
  let fE := isogMap (FractionRing (MvPowerSeries (Fin 2) QGauss))
  let q0 := fPt curveE0 isElliptic_E0 hz0 hz0_ne
  let q1 := fPt curveE0 isElliptic_E0 hz1 hz1_ne
  have hma : fE (q0 + q1) = fE q0 + fE q1 := pt_ah_add fE q0 q1
  have hp := ((congr_arg₂ (· + ·) p0.symm p1.symm).trans
    ((hma.symm.trans (congr_arg fE (formalPt_add_pair curveE0 isElliptic_E0))).trans pF)).symm.trans hadd
  exact (formalPt_eq_of_x_div_y curveE1 isElliptic_E1 _ _ _ _ hp : pSb _ psi1K = _)

private lemma hhom2_E1W :
    pSb (FGL curveE1) (pMp (cSub curveW).subtype psi2R) =
      mSb ![pSb (mX 0) (pMp (cSub curveW).subtype psi2R),
        pSb (mX 1) (pMp (cSub curveW).subtype psi2R)] (FGL curveW) := by
  let psi2K := pMp (cSub curveW).subtype psi2R
  have h2cc : pCC psi2K = 0 := by rw [← pCf0, PowerSeries.coeff_map, pCf0, psi2R_spec.1, map_zero]
  have hc1 : pCf 1 psi2K = 1 := by simp [psi2K, PowerSeries.coeff_map, psi2R_spec.2]
  have hz0 : mCC (mX (R := QGauss) (0 : Fin 2)) = 0 := by simp
  have hz1 : mCC (mX (R := QGauss) (1 : Fin 2)) = 0 := by simp
  have hz0_ne : (mX (0 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
  have hz1_ne : (mX (1 : Fin 2) : MvPowerSeries (Fin 2) QGauss) ≠ 0 := fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
  obtain ⟨_, _, p0⟩ := isoW_formalPt _ hz0 hz0_ne
  obtain ⟨_, _, p1⟩ := isoW_formalPt _ hz1 hz1_ne
  obtain ⟨_, _, pF⟩ := isoW_formalPt _ (cc_fgl curveE1) (fun hc =>
    (one_ne_zero (α := QGauss)) (by simpa [hc] using (cf_sg_fgl curveE1 0).symm))
  have hadd := formalPt_add_of_indep curveW isElliptic_W
    (cc_sub0 hz0 h2cc) (cc_sub0 hz1 h2cc) (hinj_of_c1 psi2K h2cc hc1)
  let fW := isoWEquiv (FractionRing (MvPowerSeries (Fin 2) QGauss))
  let q0 := fPt curveE1 isElliptic_E1 hz0 hz0_ne
  let q1 := fPt curveE1 isElliptic_E1 hz1 hz1_ne
  have hma : fW (q0 + q1) = fW q0 + fW q1 := pt_ae_add fW q0 q1
  have hp := ((congr_arg₂ (· + ·) p0.symm p1.symm).trans
    ((hma.symm.trans (congr_arg fW (formalPt_add_pair curveE1 isElliptic_E1))).trans pF)).symm.trans hadd
  exact (formalPt_eq_of_x_div_y curveW isElliptic_W _ _ _ _ hp : pSb _ psi2K = _)

private lemma fgl_hom_inv {p q : PowerSeries QGauss} (hp0 : pCC p = 0) (hq0 : pCC q = 0)
    (hl : (pSb p q : PowerSeries QGauss) = pX) (hr : (pSb q p : PowerSeries QGauss) = pX)
    (hh : pSb (FGL curveE0) p = mSb ![pSb (mX 0) p, pSb (mX 1) p] (FGL curveW)) :
    pSb (FGL curveW) q = mSb ![pSb (mX 0) q, pSb (mX 1) q] (FGL curveE0) := by
  have hz0 : mCC (mX (R := QGauss) (0 : Fin 2)) = 0 := by simp
  have hz1 : mCC (mX (R := QGauss) (1 : Fin 2)) = 0 := by simp
  let vq : Fin 2 → MvPowerSeries (Fin 2) QGauss := ![pSb (mX 0) q, pSb (mX 1) q]
  let vp : Fin 2 → MvPowerSeries (Fin 2) QGauss := ![pSb (mX 0) p, pSb (mX 1) p]
  have hhs : MvPowerSeries.HasSubst vq := mhs_pair (cc_sub0 hz0 hq0) (cc_sub0 hz1 hq0)
  have h1 := congr_arg (mSb (S := QGauss) vq) hh
  change mSb vq (mSb (fun _ => FGL curveE0) p) = mSb vq (mSb vp (FGL curveW)) at h1
  rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc (cc_fgl curveE0))) hhs,
    MvPowerSeries.subst_comp_subst_apply
      (mhs_pair (cc_sub0 hz0 hp0) (cc_sub0 hz1 hp0)) hhs] at h1
  have hvec : (fun s => mSb (S := QGauss) vq (vp s)) = mX := by
    funext j; have hj : mCC (mX (R := QGauss) j) = 0 := by simp
    have hjv : vp j = mSb (fun _ : Unit => mX j) p := by fin_cases j <;> rfl
    rw [hjv, MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc hj)) hhs]
    change pSb (mSb (S := QGauss) vq (mX (R := QGauss) j)) p = mX j
    have hvqj : mSb (S := QGauss) vq (mX (R := QGauss) j) = pSb (mX j) q := by
      have := MvPowerSeries.subst_X (R := QGauss) hhs j; fin_cases j <;> exact this
    rw [hvqj, ← PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hq0) (hasSubst_of_cc hj),
      hr, PowerSeries.subst_X (hasSubst_of_cc hj)]
  change pSb (mSb vq (FGL curveE0)) p = mSb (fun s => mSb (S := QGauss) vq (vp s)) (FGL curveW) at h1
  rw [hvec, MvPowerSeries.subst_self] at h1
  have h2 := congr_arg (fun t : MvPowerSeries (Fin 2) QGauss => pSb t q) h1
  have hcc_sub : mCC (mSb vq (FGL curveE0)) = 0 :=
    cc_msub0 (cc_sub0 hz0 hq0) (cc_sub0 hz1 hq0) (cc_fgl curveE0)
  change pSb (pSb _ p) q = _ at h2
  rw [← PowerSeries.subst_comp_subst_apply (hasSubst_of_cc hp0) (hasSubst_of_cc hcc_sub),
    hl, PowerSeries.subst_X (hasSubst_of_cc hcc_sub)] at h2
  exact h2.symm

private lemma extraEndSeriesR_isEnd :
    IsFormalGroupEnd (FGL (cMod curveW)) extraEndSeriesR := by
  let R := cSub curveW
  let iR : R := ⟨iG, iG_mem_coeffSubring_W⟩
  let psi : PowerSeries R := pSb psi1R psi2R
  have hpsi_cc : pCC psi = 0 := cc_sub0 psi1R_spec.1 psi2R_spec.1
  have hpsi_c1 : pCf 1 psi = 1 := by
    rw [cf1_sub psi1R_spec.1, psi2R_spec.2, psi1R_spec.2, one_mul]
  let psiInv : PowerSeries R := seriesInv psi
  have hfinv0 : pCC psiInv = 0 := constantCoeff_seriesInv hpsi_cc hpsi_c1
  refine isFormalGroupEnd_of_map_inj (φ := R.subtype) Subtype.val_injective (cMod curveW) _ ?_
  let psi1K := pMp R.subtype psi1R
  let psi2K := pMp R.subtype psi2R
  let psiK := pMp R.subtype psi
  let psiInvK := pMp R.subtype psiInv
  let iX : PowerSeries QGauss := pC iG * pX
  have h1cc : pCC psi1K = 0 := by rw [← pCf0, PowerSeries.coeff_map, pCf0, psi1R_spec.1, map_zero]
  have h2cc : pCC psi2K = 0 := by rw [← pCf0, PowerSeries.coeff_map, pCf0, psi2R_spec.1, map_zero]
  have hpsiK_eq : psiK = pSb psi1K psi2K := mp_pSb R.subtype psi1R_spec.1 psi2R
  have hpsiK_cc : pCC psiK = 0 := hpsiK_eq ▸ cc_sub0 h1cc h2cc
  have hinvK_cc : pCC psiInvK = 0 := by rw [← pCf0, PowerSeries.coeff_map, pCf0, hfinv0, map_zero]
  have hiX_cc : pCC iX = 0 := by simp [iX]
  have hhom_psi : pSb (FGL curveE0) psiK = mSb ![pSb (mX 0) psiK, pSb (mX 1) psiK] (FGL curveW) :=
    hpsiK_eq ▸ (fge_comp (cc_fgl curveE0) (cc_fgl curveE1) h1cc h2cc hhom1_E0E1 hhom2_E1W).2
  have hinv_l : (pSb psiK psiInvK : PowerSeries QGauss) = pX :=
    ((mp_pSb R.subtype hpsi_cc psiInv).symm.trans
      (congr_arg (pMp R.subtype) (subst_seriesInv_left hpsi_cc hpsi_c1))).trans
      (PowerSeries.map_X R.subtype)
  have hinv_r : (pSb psiInvK psiK : PowerSeries QGauss) = pX :=
    ((mp_pSb R.subtype hfinv0 psi).symm.trans
      (congr_arg (pMp R.subtype) (subst_seriesInv_right hpsi_cc hpsi_c1))).trans
      (PowerSeries.map_X R.subtype)
  have hhom_inv := fgl_hom_inv hpsiK_cc hinvK_cc hinv_l hinv_r hhom_psi
  have hgK_eq : pMp R.subtype extraEndSeriesR = pSb (pSb psiInvK iX : PowerSeries QGauss) psiK := by
    have hm := mp_pSb R.subtype (show pCC (pC iR * psiInv) = 0 by simp [hfinv0]) psi
    change pMp R.subtype extraEndSeriesR = pSb (pMp R.subtype (pC iR * psiInv)) psiK at hm
    rw [hm, map_mul, PowerSeries.map_C]
    have h2 : (pSb psiInvK iX : PowerSeries QGauss) = pC iG * psiInvK := by
      simp only [iX, subst_map_mul hinvK_cc, subst_map_C hinvK_cc,
        PowerSeries.subst_X (hasSubst_of_cc hinvK_cc)]; rfl
    rw [h2]; rfl
  change IsFormalGroupEnd (FGL curveW) (pMp R.subtype extraEndSeriesR)
  rw [hgK_eq]
  have hstep1 := fge_comp (cc_fgl curveW) (cc_fgl curveE0) hinvK_cc hiX_cc hhom_inv hhom_i_E0
  exact fge_comp (cc_fgl curveW) (cc_fgl curveE0) hstep1.1 hpsiK_cc hstep1.2 hhom_psi

private noncomputable def extraEndR : FormalGroupEnd (FGL (cMod curveW)) :=
  ⟨extraEndSeriesR, extraEndSeriesR_isEnd⟩

private lemma coeff_one_extraEndR :
    pCf 1 (pMp (cSub curveW).subtype extraEndR.1) = iG := by
  have hpsi0 : pCC (pSb psi1R psi2R) = 0 := cc_sub0 psi1R_spec.1 psi2R_spec.1
  have hpsi1 : pCf 1 (pSb psi1R psi2R) = 1 := by
    rw [cf1_sub psi1R_spec.1, psi1R_spec.2, psi2R_spec.2, mul_one]
  have harg0 : pCC (pC (⟨iG, iG_mem_coeffSubring_W⟩ : cSub curveW) *
      seriesInv (pSb psi1R psi2R)) = 0 := by
    rw [map_mul, constantCoeff_seriesInv hpsi0 hpsi1, mul_zero]
  have hc : pCf 1 extraEndSeriesR = ⟨iG, iG_mem_coeffSubring_W⟩ := by
    dsimp only [extraEndSeriesR]
    rw [cf1_sub harg0, PowerSeries.coeff_C_mul, coeff_one_seriesInv hpsi0 hpsi1,
      hpsi1, one_mul, mul_one]
  exact (PowerSeries.coeff_map (cSub curveW).subtype 1 extraEndSeriesR).trans
    (congr_arg Subtype.val hc)

private noncomputable def gaussFormalEndR (a b : ℤ) :
    FormalGroupEnd (FGL (cMod curveW)) := by
  let R := cSub curveW
  let MW := cMod curveW
  let fa : PowerSeries R := iFE MW a
  let fb : PowerSeries R := pSb extraEndR.1 (iFE MW b)
  let h : PowerSeries R := mSb ![fa, fb] (FGL MW)
  refine ⟨h, isFormalGroupEnd_of_map_inj (φ := (cSub curveW).subtype) Subtype.val_injective MW h ?_⟩
  change IsFormalGroupEnd (FGL curveW) (pMp R.subtype h)
  have hfaK : pMp R.subtype fa = iFE curveW a := map_intFormalEnd _ _ a
  have hfa0 : pCC fa = 0 := Subtype.val_injective <| by
    change R.subtype (pCC fa) = 0
    rw [← pCf0, ← PowerSeries.coeff_map, hfaK,
      pCf0, (iFE_spec curveW isElliptic_W a).1.1]
  have hfbK : pMp R.subtype fb =
      pSb (pMp R.subtype extraEndR.1) (iFE curveW b) := by
    have hm := mp_pSb R.subtype extraEndR.2.1 (iFE MW b)
    rw [map_intFormalEnd] at hm; exact hm
  have hgK : IsFormalGroupEnd (FGL curveW) (pMp R.subtype extraEndR.1) := by
    have hcc : pCC (pMp R.subtype extraEndR.1) = 0 := by
      rw [← pCf0, PowerSeries.coeff_map,
        pCf0, extraEndR.2.1, map_zero]
    refine ⟨hcc, ?_⟩
    have hm := congr_arg (mMp R.subtype) extraEndR.2.2
    have hX0r : mCC (mX (R := R) (0 : Fin 2)) = 0 := by simp
    have hX1r : mCC (mX (R := R) (1 : Fin 2)) = 0 := by simp
    have hL' := mp_pSb R.subtype (cc_fgl MW) extraEndR.1
    have hR' := mp_mSb R.subtype (cc_sub0 hX0r extraEndR.2.1)
      (cc_sub0 hX1r extraEndR.2.1) (FGL MW)
    rw [map_formalGroupLaw] at hL' hR'
    have htot := hL'.symm.trans (hm.trans hR')
    refine htot.trans (congr_arg (fun v => mSb v (FGL curveW)) ?_)
    funext j; fin_cases j
    · exact (mp_pSb R.subtype hX0r extraEndR.1).trans (by rw [MvPowerSeries.map_X]; rfl)
    · exact (mp_pSb R.subtype hX1r extraEndR.1).trans (by rw [MvPowerSeries.map_X]; rfl)
  have hfb_end : IsFormalGroupEnd (FGL curveW) (pMp R.subtype fb) := by
    rw [hfbK]
    have hb_end := (iFE_spec curveW isElliptic_W b).1
    exact fge_comp (cc_fgl curveW)
      (cc_fgl curveW) hgK.1 hb_end.1 hgK.2 hb_end.2
  have hfb0 : pCC fb = 0 := Subtype.val_injective <| by
    change R.subtype (pCC fb) = 0
    rw [← pCf0, ← PowerSeries.coeff_map,
      pCf0, hfb_end.1]
  have hhK : pMp R.subtype h =
      mSb ![pMp R.subtype fa, pMp R.subtype fb]
        (FGL curveW) := by
    have hm : pMp R.subtype h =
        mSb ![pMp R.subtype fa, pMp R.subtype fb]
          (mMp R.subtype (FGL MW)) :=
      mp_mSb R.subtype hfa0 hfb0 (FGL MW)
    rwa [map_formalGroupLaw] at hm
  rw [hhK]
  exact (fge_fadd curveW isElliptic_W
    (by rw [hfaK]; exact (iFE_spec curveW isElliptic_W a).1) hfb_end).1

private lemma coeff_one_gaussFormalEndR (a b : ℤ) :
    pCf 1 (pMp (cSub curveW).subtype (gaussFormalEndR a b).1) =
      (a : QGauss) + (b : QGauss) * iG := by
  let R := cSub curveW
  let MW := cMod curveW
  let fa : PowerSeries R := iFE MW a
  let fb : PowerSeries R := pSb extraEndR.1 (iFE MW b)
  have hfaK : pMp R.subtype fa = iFE curveW a := map_intFormalEnd _ _ a
  have hfa_end : IsFormalGroupEnd (FGL curveW) (pMp R.subtype fa) := by
    rw [hfaK]; exact (iFE_spec curveW isElliptic_W a).1
  have hfa0 : pCC fa = 0 := Subtype.val_injective <| by
    change R.subtype (pCC fa) = 0
    rw [← pCf0, ← PowerSeries.coeff_map,
      pCf0, hfa_end.1]
  have hfbK : pMp R.subtype fb =
      pSb (pMp R.subtype extraEndR.1) (iFE curveW b) := by
    have hm := mp_pSb R.subtype extraEndR.2.1 (iFE MW b)
    rw [map_intFormalEnd] at hm; exact hm
  have hgK0 : pCC (pMp R.subtype extraEndR.1) = 0 := by
    rw [← pCf0, PowerSeries.coeff_map,
      pCf0, extraEndR.2.1, map_zero]
  have hfb0 : pCC fb = 0 := Subtype.val_injective <| by
    change R.subtype (pCC fb) = 0
    rw [← pCf0, ← PowerSeries.coeff_map, hfbK,
      pCf0]
    exact cc_sub0 hgK0 (iFE_spec curveW isElliptic_W b).1.1
  have hgK : IsFormalGroupEnd (FGL curveW) (pMp R.subtype extraEndR.1) := by
    refine ⟨hgK0, ?_⟩
    have hm := congr_arg (mMp R.subtype) extraEndR.2.2
    have hX0r : mCC (mX (R := R) (0 : Fin 2)) = 0 := by simp
    have hX1r : mCC (mX (R := R) (1 : Fin 2)) = 0 := by simp
    have hL' := mp_pSb R.subtype (cc_fgl MW) extraEndR.1
    have hR' := mp_mSb R.subtype (cc_sub0 hX0r extraEndR.2.1)
      (cc_sub0 hX1r extraEndR.2.1) (FGL MW)
    rw [map_formalGroupLaw] at hL' hR'
    refine (hL'.symm.trans (hm.trans hR')).trans
      (congr_arg (fun v => mSb v (FGL curveW)) ?_)
    funext j; fin_cases j
    · exact (mp_pSb R.subtype hX0r extraEndR.1).trans (by rw [MvPowerSeries.map_X]; rfl)
    · exact (mp_pSb R.subtype hX1r extraEndR.1).trans (by rw [MvPowerSeries.map_X]; rfl)
  have hfb_end : IsFormalGroupEnd (FGL curveW) (pMp R.subtype fb) := by
    rw [hfbK]
    have hb_end := (iFE_spec curveW isElliptic_W b).1
    exact fge_comp (cc_fgl curveW)
      (cc_fgl curveW) hgK.1 hb_end.1 hgK.2 hb_end.2
  have hgdef : (gaussFormalEndR a b).1 = mSb ![fa, fb] (FGL MW) := rfl
  rw [hgdef]
  have hhK := mp_mSb R.subtype hfa0 hfb0 (FGL MW)
  rw [show pMp R.subtype (mSb ![fa, fb] (FGL MW)) =
      mSb ![pMp R.subtype fa, pMp R.subtype fb]
        (FGL curveW) from by rw [map_formalGroupLaw] at hhK; exact hhK,
    (fge_fadd curveW isElliptic_W hfa_end hfb_end).2,
    hfaK, (iFE_spec curveW isElliptic_W a).2,
    hfbK, cf1_sub hgK0, (iFE_spec curveW isElliptic_W b).2,
    coeff_one_extraEndR]

private noncomputable def psFactor {K : Type*} [Field K] {f : PowerSeries K} (hf : f ≠ 0) :
    { p : ℕ × PowerSeries K // pCC p.2 ≠ 0 ∧
      f = pX ^ p.1 * p.2 } := by
  have hex : ∃ n : ℕ, pCf n f ≠ 0 := by
    by_contra hc; push Not at hc; apply hf; ext n; exact hc n
  let m := Nat.find hex
  let u : PowerSeries K := PowerSeries.mk fun k => pCf (k + m) f
  refine ⟨(m, u), ?_, ?_⟩
  · rw [← pCf0, PowerSeries.coeff_mk, zero_add]
    exact Nat.find_spec hex
  · ext n
    have hmul : ∀ (k j : ℕ) (g : PowerSeries K),
        pCf j (pX ^ k * g) =
          if k ≤ j then pCf (j - k) g else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro j g
        rw [pow_succ', mul_assoc]
        cases j with
        | zero => simp
        | succ j' =>
          rw [pCfSX, ih j' g]
          by_cases h : k ≤ j'
          · rw [if_pos h, if_pos (Nat.succ_le_succ h), Nat.succ_sub_succ]
          · rw [if_neg h, if_neg (by omega)]
    rw [hmul m n u]
    by_cases h : m ≤ n
    · rw [if_pos h]; simp only [u, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
    · rw [if_neg h]; exact Classical.not_not.mp (Nat.find_min hex (by omega))

private lemma isUnit_ps_of_cc {K : Type*} [Field K] {u : PowerSeries K}
    (hu : pCC u ≠ 0) : IsUnit u := by
  let c := pCC u
  let v := 1 - pC c⁻¹ * u
  have hv : pCC v = 0 := by simp [v, c, inv_mul_cancel₀ hu]
  have h1 : u * (pC c⁻¹ * gInv v) = 1 := by
    calc u * (pC c⁻¹ * gInv v)
        = (1 - v) * gInv v := by simp only [v]; ring
      _ = 1 := geomInvOneSub_mul hv
  exact IsUnit.of_mul_eq_one _ h1

private lemma frFactor {K : Type*} [Field K] {r : FractionRing (PowerSeries K)} (hr : r ≠ 0) :
    let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
    ∃ (k : ℤ) (u : PowerSeries K), pCC u ≠ 0 ∧
      r = ι pX ^ k * ι u := by
  intro ι
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (PowerSeries K)) r
  have hb_ne : (b : PowerSeries K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb_ι : ι b ≠ 0 := mt (fun h => frInj (PowerSeries K) _
    (h.trans (map_zero ι).symm)) hb_ne
  have hrb : r * ι b = ι a := by
    rw [mul_comm, ← hab]; exact IsLocalization.mk'_spec' (FractionRing (PowerSeries K)) a ⟨b, hb⟩
  have ha_ne : a ≠ 0 := fun hk => hr (mul_right_cancel₀ hb_ι (by rw [hrb, hk, map_zero, zero_mul]))
  obtain ⟨pa, hua, hfa⟩ := psFactor ha_ne
  obtain ⟨pb, hub, hfb⟩ := psFactor hb_ne
  let ma := pa.1; let ua := pa.2; let mb := pb.1; let ub := pb.2
  change pCC ua ≠ 0 at hua
  change a = pX ^ ma * ua at hfa
  change pCC ub ≠ 0 at hub
  change b = pX ^ mb * ub at hfb
  obtain ⟨ubU, hubU⟩ := isUnit_ps_of_cc hub
  let u : PowerSeries K := ua * ↑(ubU⁻¹)
  have hub_mul : ub * ↑(ubU⁻¹) = 1 := by
    have h1 : (ubU : PowerSeries K) * ↑(ubU⁻¹) = 1 := Units.mul_inv ubU
    rwa [hubU] at h1
  have hu_cc : pCC u ≠ 0 := by
    have h1 := congr_arg pCC hub_mul
    rw [map_mul, map_one] at h1
    rw [show pCC u =
      pCC ua * pCC (↑(ubU⁻¹) : PowerSeries K) from
      map_mul _ _ _]
    exact mul_ne_zero hua fun hk => one_ne_zero (by rw [hk, mul_zero] at h1; exact h1.symm)
  have hX_ne : ι pX ≠ 0 := mt (fun h => frInj (PowerSeries K) _
    (h.trans (map_zero ι).symm)) PowerSeries.X_ne_zero
  refine ⟨(ma : ℤ) - (mb : ℤ), u, hu_cc, ?_⟩
  apply mul_right_cancel₀ hb_ι
  rw [hrb, hfa, hfb]
  simp only [u, map_mul, map_pow, zpow_sub₀ hX_ne, zpow_natCast]
  have hub_ι : ι ub * ι (↑(ubU⁻¹)) = 1 := by simpa only [map_mul, map_one] using congr_arg ι hub_mul
  have hXmb : ι pX ^ mb ≠ 0 := pow_ne_zero mb hX_ne
  calc ι pX ^ ma * ι ua
      = (ι pX ^ ma / ι pX ^ mb * ι pX ^ mb) *
        (ι ua * (ι ub * ι (↑(ubU⁻¹)))) := by rw [div_mul_cancel₀ _ hXmb, hub_ι, mul_one]
    _ = ι pX ^ ma / ι pX ^ mb * (ι ua * ι (↑(ubU⁻¹))) *
        (ι pX ^ mb * ι ub) := by ring

private noncomputable def frOrd {K : Type*} [Field K] {r : FractionRing (PowerSeries K)}
    (hr : r ≠ 0) : ℤ :=
  (frFactor hr).choose

private lemma frOrd_unique {K : Type*} [Field K] {r : FractionRing (PowerSeries K)} (hr : r ≠ 0)
    {k : ℤ} {u : PowerSeries K} (hu : pCC u ≠ 0)
    (heq : r = algebraMap (PowerSeries K) _ pX ^ k * algebraMap (PowerSeries K) _ u) :
    frOrd hr = k := by
  let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
  have hinj := frInj (PowerSeries K) (FractionRing (PowerSeries K))
  have hX : ι pX ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm))
    PowerSeries.X_ne_zero
  obtain ⟨u₀, hu₀, h₀⟩ := (frFactor hr).choose_spec
  set k₀ := frOrd hr
  have hcomb : ι pX ^ k₀ * ι u₀ = ι pX ^ k * ι u := h₀.symm.trans heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = k₀ + (d + 1 : ℕ) := ⟨(k - k₀ - 1).toNat, by omega⟩
    have : ι u₀ = ι (pX ^ (d + 1) * u) := by
      apply mul_left_cancel₀ (zpow_ne_zero k₀ hX)
      rw [hcomb, hd, zpow_add₀ hX, zpow_natCast, map_mul, map_pow]; ring
    have := congr_arg pCC (hinj this)
    simp [pow_succ] at this; exact hu₀ this
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k₀ = k + (d + 1 : ℕ) := ⟨(k₀ - k - 1).toNat, by omega⟩
    have : ι u = ι (pX ^ (d + 1) * u₀) := by
      apply mul_left_cancel₀ (zpow_ne_zero k hX)
      rw [← hcomb, hd, zpow_add₀ hX, zpow_natCast, map_mul, map_pow]; ring
    have := congr_arg pCC (hinj this)
    simp [pow_succ] at this; exact hu this

private lemma frOrd_mul {K : Type*} [Field K] {a b : FractionRing (PowerSeries K)}
    (ha : a ≠ 0) (hb : b ≠ 0) : frOrd (mul_ne_zero ha hb) = frOrd ha + frOrd hb := by
  have hX : algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) pX ≠ 0 :=
    mt (fun h => frInj (PowerSeries K) _ (h.trans (map_zero _).symm))
      PowerSeries.X_ne_zero
  obtain ⟨ua, hua, ea⟩ := (frFactor ha).choose_spec
  obtain ⟨ub, hub, eb⟩ := (frFactor hb).choose_spec
  refine frOrd_unique (mul_ne_zero ha hb) (u := ua * ub) (by simp [hua, hub]) ?_
  have ea' : a = algebraMap (PowerSeries K) _ pX ^ frOrd ha *
      algebraMap (PowerSeries K) _ ua := ea
  have eb' : b = algebraMap (PowerSeries K) _ pX ^ frOrd hb *
      algebraMap (PowerSeries K) _ ub := eb
  exact (congr_arg₂ (· * ·) ea' eb').trans (by rw [zpow_add₀ hX, map_mul, mul_mul_mul_comm])

private lemma frOrd_inv {K : Type*} [Field K] {a : FractionRing (PowerSeries K)} (ha : a ≠ 0) :
    frOrd (inv_ne_zero ha) = -frOrd ha := by
  have h1 : frOrd (one_ne_zero (α := FractionRing (PowerSeries K))) = 0 :=
    frOrd_unique one_ne_zero (k := 0) (u := 1) one_ne_zero (by simp)
  have := frOrd_mul (inv_ne_zero ha) ha
  rw [show frOrd (mul_ne_zero (inv_ne_zero ha) ha) = 0 by
    have heq : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
    obtain ⟨u, hu, eu⟩ := (frFactor (mul_ne_zero (inv_ne_zero ha) ha)).choose_spec
    exact (frOrd_unique one_ne_zero (k := frOrd (mul_ne_zero (inv_ne_zero ha) ha)) hu
      (heq.symm.trans eu)).symm.trans h1] at this
  omega

private lemma frOrd_div {K : Type*} [Field K] {a b : FractionRing (PowerSeries K)}
    (ha : a ≠ 0) (hb : b ≠ 0) : frOrd (div_ne_zero ha hb) = frOrd ha - frOrd hb := by
  have : frOrd (div_ne_zero ha hb) = frOrd (mul_ne_zero ha (inv_ne_zero hb)) := by
    obtain ⟨u, hu, eu⟩ := (frFactor (mul_ne_zero ha (inv_ne_zero hb))).choose_spec
    exact frOrd_unique (div_ne_zero ha hb) hu ((div_eq_mul_inv a b).trans eu)
  rw [this, frOrd_mul ha (inv_ne_zero hb), frOrd_inv hb]; ring

private lemma frOrd_pow {K : Type*} [Field K] {a : FractionRing (PowerSeries K)}
    (ha : a ≠ 0) (n : ℕ) : frOrd (pow_ne_zero n ha) = n * frOrd ha := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact frOrd_unique (pow_ne_zero 0 ha) (k := 0) (u := 1) one_ne_zero
      (by rw [pow_zero, zpow_zero, map_one, one_mul])
  | succ k ih =>
    have : frOrd (pow_ne_zero (k + 1) ha) = frOrd (mul_ne_zero (pow_ne_zero k ha) ha) := by
      obtain ⟨u, hu, eu⟩ := (frFactor (mul_ne_zero (pow_ne_zero k ha) ha)).choose_spec
      exact frOrd_unique _ hu ((pow_succ a k).trans eu)
    rw [this, frOrd_mul (pow_ne_zero k ha) ha, ih]; push_cast; ring

private lemma frOrd_add_of_lt {K : Type*} [Field K] {a b : FractionRing (PowerSeries K)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hlt : frOrd ha < frOrd hb) :
    a + b ≠ 0 ∧ ∀ h : a + b ≠ 0, frOrd h = frOrd ha := by
  let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
  have hX : ι pX ≠ 0 := mt (fun h => frInj (PowerSeries K) _
    (h.trans (map_zero ι).symm)) PowerSeries.X_ne_zero
  obtain ⟨ua, hua, ea⟩ := (frFactor ha).choose_spec
  obtain ⟨ub, hub, eb⟩ := (frFactor hb).choose_spec
  obtain ⟨d, hd⟩ : ∃ d : ℕ, frOrd hb = frOrd ha + (d + 1 : ℕ) :=
    ⟨(frOrd hb - frOrd ha - 1).toNat, by omega⟩
  let u := ua + pX ^ (d + 1) * ub
  have hu : pCC u ≠ 0 := by simpa [u, pow_succ] using hua
  have heq : a + b = ι pX ^ frOrd ha * ι u := by
    have hzb : ι pX ^ frOrd hb =
        ι pX ^ frOrd ha * ι (pX ^ (d + 1)) := by
      rw [hd, zpow_add₀ hX, zpow_natCast, map_pow]
    refine (congr_arg₂ (· + ·) ea eb).trans ?_
    change ι pX ^ frOrd ha * ι ua + ι pX ^ frOrd hb * ι ub = _
    rw [hzb]; simp only [u, map_add, map_mul]; ring
  have hne : a + b ≠ 0 := by
    rw [heq]; exact mul_ne_zero (zpow_ne_zero _ hX)
      (mt (fun h => frInj (PowerSeries K) _ (h.trans (map_zero ι).symm))
        fun hk => hu (by rw [hk, map_zero]))
  exact ⟨hne, fun h => frOrd_unique h hu heq⟩

private lemma frOrd_add_ge {K : Type*} [Field K] {a b : FractionRing (PowerSeries K)}
    {m : ℤ} (ha : ∀ h : a ≠ 0, m ≤ frOrd h) (hb : ∀ h : b ≠ 0, m ≤ frOrd h)
    (hab : a + b ≠ 0) : m ≤ frOrd hab := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := by simpa using hab
    obtain ⟨u, hu, eu⟩ := (frFactor hb0).choose_spec
    rw [frOrd_unique hab hu ((zero_add b).trans eu)]; exact hb hb0
  · by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨u, hu, eu⟩ := (frFactor ha0).choose_spec
      rw [frOrd_unique hab hu ((add_zero a).trans eu)]; exact ha ha0
    · let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
      have hX : ι pX ≠ 0 := mt (fun h => frInj (PowerSeries K) _
        (h.trans (map_zero ι).symm)) PowerSeries.X_ne_zero
      obtain ⟨ua, _, ea⟩ := (frFactor ha0).choose_spec
      obtain ⟨ub, _, eb⟩ := (frFactor hb0).choose_spec
      obtain ⟨da, hda⟩ : ∃ da : ℕ, frOrd ha0 = m + da := ⟨(frOrd ha0 - m).toNat, by have := ha ha0; omega⟩
      obtain ⟨db, hdb⟩ : ∃ db : ℕ, frOrd hb0 = m + db := ⟨(frOrd hb0 - m).toNat, by have := hb hb0; omega⟩
      let w : PowerSeries K := pX ^ da * ua + pX ^ db * ub
      have heq : a + b = ι pX ^ m * ι w := by
        conv_lhs => rw [ea, eb]
        change ι pX ^ frOrd ha0 * ι ua + ι pX ^ frOrd hb0 * ι ub = _
        rw [hda, hdb, zpow_add₀ hX, zpow_add₀ hX, zpow_natCast, zpow_natCast]
        simp only [w, map_add, map_mul, map_pow]; ring
      have hw : w ≠ 0 := fun hk => hab (by rw [heq, hk, map_zero, mul_zero])
      obtain ⟨⟨dw, uw⟩, huw, hfw⟩ := psFactor hw
      have heq2 : a + b = ι pX ^ (m + dw) * ι uw := by
        rw [heq, hfw, map_mul, map_pow, zpow_add₀ hX, zpow_natCast, mul_assoc]
      rw [frOrd_unique hab huw heq2]; omega

private lemma exists_ps_of_frOrd_nonneg {K : Type*} [Field K] {r : FractionRing (PowerSeries K)}
    (h : ∀ hr : r ≠ 0, 0 ≤ frOrd hr) :
    ∃ f : PowerSeries K, algebraMap (PowerSeries K) _ f = r ∧
      ((∀ hr : r ≠ 0, 1 ≤ frOrd hr) → pCC f = 0) := by
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr], fun _ => by simp⟩
  · obtain ⟨u, hu, eu⟩ := (frFactor hr).choose_spec
    obtain ⟨d, hd⟩ : ∃ d : ℕ, frOrd hr = d := ⟨(frOrd hr).toNat, by have := h hr; omega⟩
    refine ⟨pX ^ d * u, ?_, fun h1 => ?_⟩
    · rw [map_mul, map_pow, eu]; change _ = _ ^ frOrd hr * _; rw [hd, zpow_natCast]
    · have hd1 : 1 ≤ d := by have := h1 hr; omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp [pow_succ]

private lemma frOrd_gen_x_y {K : Type*} [Field K] (W : WeierstrassCurve K) :
    let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
    let z := ι pX
    let w := ι (wW W)
    ∃ (hx : z / w ≠ 0) (hy : -1 / w ≠ 0), frOrd hx = -2 ∧ frOrd hy = -3 := by
  intro ι z w
  have hinj := frInj (PowerSeries K) (FractionRing (PowerSeries K))
  have hz : z ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) PowerSeries.X_ne_zero
  have hw_ps : wW W ≠ 0 := fun hk => (one_ne_zero (α := K))
    (by simpa [hk] using (coeff_three_weierstrassW W).symm)
  have hw : w ≠ 0 := mt (fun h => hinj (h.trans (map_zero ι).symm)) hw_ps
  have hzo : frOrd hz = 1 := frOrd_unique hz (k := 1) (u := 1) (by simp) (by simp [z]; rfl)
  have hwo : frOrd hw = 3 := frOrd_unique hw (k := 3) (u := weierstrassWUnit W)
    (by rw [constantCoeff_weierstrassWUnit]; exact one_ne_zero)
    (by change ι (wW W) = _; rw [weierstrassW_eq_X_pow_three_mul, map_mul, map_pow]; rfl)
  have hn1 : (-1 : FractionRing (PowerSeries K)) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hn1o : frOrd hn1 = 0 := frOrd_unique hn1 (k := 0) (u := -1) (neg_ne_zero.mpr one_ne_zero) (by simp)
  exact ⟨div_ne_zero hz hw, div_ne_zero hn1 hw,
    by rw [frOrd_div hz hw, hzo, hwo]; norm_num, by rw [frOrd_div hn1 hw, hn1o, hwo]; norm_num⟩

private lemma frOrd_poly_eval {K : Type*} [Field K] {x : FractionRing (PowerSeries K)}
    (hx : x ≠ 0) (hxo : frOrd hx = -2) {P : Polynomial K} (hP : P ≠ 0) :
    ∃ h : Polynomial.aeval x P ≠ 0, frOrd h = -(2 * (P.natDegree : ℤ)) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    let Q := P.eraseLead
    have hdecomp : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ n + Q := by
      have h := (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff P).symm
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hn, add_comm] at h
      exact h
    have hc_ne : algebraMap K (FractionRing (PowerSeries K)) P.leadingCoeff ≠ 0 := fun hk =>
      hlc ((algebraMap K (FractionRing (PowerSeries K))).injective (hk.trans (map_zero _).symm))
    have hlead_ne : algebraMap K (FractionRing (PowerSeries K)) P.leadingCoeff * x ^ n ≠ 0 :=
      mul_ne_zero hc_ne (pow_ne_zero n hx)
    have hlead_ord : frOrd hlead_ne = -(2 * (n : ℤ)) := by
      have hc_ord : frOrd hc_ne = 0 :=
        frOrd_unique hc_ne (k := 0) (u := pC P.leadingCoeff)
          (by simpa using hlc) (by simp; rfl)
      rw [frOrd_mul hc_ne (pow_ne_zero n hx), hc_ord, frOrd_pow hx, hxo]; ring
    have haev : Polynomial.aeval x P =
        algebraMap K _ P.leadingCoeff * x ^ n + Polynomial.aeval x Q := by
      conv_lhs => rw [hdecomp]
      simp [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    by_cases hQ : Q = 0
    · refine ⟨by rw [haev, hQ, map_zero, add_zero]; exact hlead_ne, ?_⟩
      obtain ⟨u, hu, eu⟩ := (frFactor hlead_ne).choose_spec
      exact (frOrd_unique _ hu (by rw [haev, hQ, map_zero, add_zero]; exact eu)).trans hlead_ord
    · have hQlt : Q.natDegree < n := by
        rw [← hn]; exact Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P |>.resolve_right hQ
      obtain ⟨hQne, hQo⟩ := ih Q.natDegree hQlt hQ rfl
      have hlt : frOrd hlead_ne < frOrd hQne := by rw [hlead_ord, hQo]; omega
      obtain ⟨hsum, hso⟩ := frOrd_add_of_lt hlead_ne hQne hlt
      refine ⟨haev ▸ hsum, ?_⟩
      rw [show frOrd (haev ▸ hsum) = frOrd hsum from by
        obtain ⟨u, hu, eu⟩ := (frFactor hsum).choose_spec
        exact frOrd_unique _ hu (haev.trans eu), hso hsum, hlead_ord]

private lemma eval_genPt_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K)
    {q : MvPolynomial (Fin 2) K}
    {L₀ : Type} [Field L₀] [Algebra K L₀] {x₀ y₀ : L₀}
    (heq₀ : (W.toAffine.baseChange L₀).Equation x₀ y₀)
    (hq₀ : mpE ![x₀, y₀] (mpM (algebraMap K L₀) q) ≠ 0) :
    let L := FractionRing (PowerSeries K)
    let ι := algebraMap (PowerSeries K) L
    let z := ι pX
    let w := ι (wW W)
    mpE ![z / w, -1 / w] (mpM (algebraMap K L) q) ≠ 0 := by

  have hred : ∃ A B : Polynomial K, ∀ (F : Type) [Field F] [Algebra K F] (x y : F),
      (W.toAffine.baseChange F).Equation x y →
      mpE ![x, y] (mpM (algebraMap K F) q) =
        Polynomial.aeval x A + Polynomial.aeval x B * y := by
    refine @MvPolynomial.induction_on K (Fin 2) _ (fun r =>
        ∃ A B : Polynomial K, ∀ (F : Type) [Field F] [Algebra K F] (x y : F),
          (W.toAffine.baseChange F).Equation x y →
          mpE ![x, y] (mpM (algebraMap K F) r) =
            Polynomial.aeval x A + Polynomial.aeval x B * y) q
      (fun c => ⟨Polynomial.C c, 0, fun F _ _ x y _ => by simp [Polynomial.aeval_C]⟩)
      (fun p₁ p₂ ⟨A₁, B₁, h₁⟩ ⟨A₂, B₂, h₂⟩ => ⟨A₁ + A₂, B₁ + B₂, fun F _ _ x y he => by
        rw [map_add, map_add, h₁ F x y he, h₂ F x y he, map_add, map_add]; ring⟩)
      (fun p i ⟨A, B, h⟩ => ?_)
    fin_cases i
    · refine ⟨A * Polynomial.X, B * Polynomial.X, fun F _ _ x y he => ?_⟩
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, h F x y he, Polynomial.aeval_X]
      change (Polynomial.aeval x A + Polynomial.aeval x B * y) * x = _
      ring
    · refine ⟨B * (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
          Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆),
        A - B * (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃),
        fun F _ _ x y he => ?_⟩
      have hy2 : y ^ 2 = x ^ 3 + algebraMap K F W.a₂ * x ^ 2 + algebraMap K F W.a₄ * x +
          algebraMap K F W.a₆ - (algebraMap K F W.a₁ * x + algebraMap K F W.a₃) * y := by
        have := (Affine.equation_iff x y).mp he
        change y ^ 2 + algebraMap K F W.a₁ * x * y + algebraMap K F W.a₃ * y =
          x ^ 3 + algebraMap K F W.a₂ * x ^ 2 + algebraMap K F W.a₄ * x +
            algebraMap K F W.a₆ at this
        linear_combination this
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, h F x y he,
        map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (Polynomial.aeval x A + Polynomial.aeval x B * y) * y = _
      linear_combination Polynomial.aeval x B * hy2
  obtain ⟨A, B, hAB⟩ := hred
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hc; push Not at hc
    exact hq₀ (by rw [hAB L₀ x₀ y₀ heq₀, hc.1, hc.2]; simp)
  intro L ι z w
  have hegen : (W.toAffine.baseChange L).Equation (z / w) (-1 / w) := by
    have h := formalPt_equation W (u := (pX : PowerSeries K))
      (pCCX (R := K)) PowerSeries.X_ne_zero
    have hself : (pSb (pX : PowerSeries K) (wW W) :
        PowerSeries K) = wW W := PowerSeries.X_subst _
    simpa only [hself] using h
  rw [hAB L (z / w) (-1 / w) hegen]
  obtain ⟨hx, hy, hxo, hyo⟩ := frOrd_gen_x_y W
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB_ne.resolve_left (not_not.mpr hA)
    obtain ⟨hBe, _⟩ := frOrd_poly_eval hx hxo hB
    rw [hA, map_zero, zero_add]; exact mul_ne_zero hBe hy
  · by_cases hB : B = 0
    · obtain ⟨hAe, _⟩ := frOrd_poly_eval hx hxo hA
      rw [hB, map_zero, zero_mul, add_zero]; exact hAe
    · obtain ⟨hAe, hAo⟩ := frOrd_poly_eval hx hxo hA
      obtain ⟨hBe, hBo⟩ := frOrd_poly_eval hx hxo hB
      have hBy : Polynomial.aeval (z / w) B * (-1 / w) ≠ 0 := mul_ne_zero hBe hy
      have hByo : frOrd hBy = -(2 * (B.natDegree : ℤ)) - 3 := by
        rw [frOrd_mul hBe hy, hBo, hyo]; ring
      have hne_ord : frOrd hAe ≠ frOrd hBy := by rw [hAo, hByo]; omega
      rcases lt_or_gt_of_ne hne_ord with hlt | hgt
      · exact (frOrd_add_of_lt hAe hBy hlt).1
      · rw [add_comm]; exact (frOrd_add_of_lt hBy hAe hgt).1

private lemma w_ord_dich {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x' y' : FractionRing (PowerSeries K)}
    (heq : (W.toAffine.baseChange (FractionRing (PowerSeries K))).Equation x' y') :
    (∃ sx sy : PowerSeries K, algebraMap (PowerSeries K) _ sx = x' ∧
      algebraMap (PowerSeries K) _ sy = y') ∨
    (∃ f : PowerSeries K, pCC f = 0 ∧ f ≠ 0 ∧ y' ≠ 0 ∧
      algebraMap (PowerSeries K) _ f = -x' / y' ∧
      x' = algebraMap (PowerSeries K) _ f /
        algebraMap (PowerSeries K) _ (pSb f (wW W)) ∧
      y' = -1 / algebraMap (PowerSeries K) _ (pSb f (wW W))) := by
  let L := FractionRing (PowerSeries K)
  let ι := algebraMap (PowerSeries K) L
  have hwe : y' ^ 2 + algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' =
      x' ^ 3 + algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' +
        algebraMap K L W.a₆ := (Affine.equation_iff x' y').mp heq
  have hordC : ∀ c : K, ∀ h : algebraMap K L c ≠ 0, frOrd h = 0 := fun c h =>
    frOrd_unique h (k := 0) (u := pC c)
      (by rw [pCCC]; intro hk; exact h (by rw [hk, map_zero]))
      (by simp; rfl)
  have hcx_ge : ∀ (c : K) (u : L) (m : ℤ), (∀ hu : u ≠ 0, m ≤ frOrd hu) →
      ∀ h : algebraMap K L c * u ≠ 0, m ≤ frOrd h := fun c u m hu h => by
    have hc : algebraMap K L c ≠ 0 := left_ne_zero_of_mul h
    have hu' : u ≠ 0 := right_ne_zero_of_mul h
    rw [frOrd_mul hc hu', hordC c hc, zero_add]; exact hu hu'
  by_cases hx_int : ∀ hx : x' ≠ 0, 0 ≤ frOrd hx
  · left
    have hy_int : ∀ hy : y' ≠ 0, 0 ≤ frOrd hy := fun hy => by
      by_contra hlt
      have hk : frOrd hy ≤ -1 := by omega
      have hy2 : frOrd (pow_ne_zero 2 hy) = 2 * frOrd hy := frOrd_pow hy 2
      have hrest_ge : ∀ h : algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' ≠ 0,
          frOrd hy ≤ frOrd h := fun h =>
        frOrd_add_ge
          (fun h1 => by
            have ha : algebraMap K L W.a₁ * x' ≠ 0 := left_ne_zero_of_mul h1
            rw [frOrd_mul ha hy]; have := hcx_ge W.a₁ x' 0 hx_int ha; omega)
          (hcx_ge W.a₃ y' (frOrd hy) (fun _ => le_rfl)) h
      have hlhs : frOrd (show y' ^ 2 + (algebraMap K L W.a₁ * x' * y' +
          algebraMap K L W.a₃ * y') ≠ 0 from by
          by_cases hr0 : algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' = 0
          · rw [hr0, add_zero]; exact pow_ne_zero 2 hy
          · exact (frOrd_add_of_lt (pow_ne_zero 2 hy) hr0
              (by have := hrest_ge hr0; omega)).1) = 2 * frOrd hy := by
        by_cases hr0 : algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' = 0
        · obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero 2 hy)).choose_spec
          exact (frOrd_unique _ hu (by rw [hr0, add_zero]; exact eu)).trans hy2
        · exact ((frOrd_add_of_lt (pow_ne_zero 2 hy) hr0
            (by have := hrest_ge hr0; omega)).2 _).trans hy2
      have hrhs_ne : x' ^ 3 + algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' +
          algebraMap K L W.a₆ ≠ 0 := by
        rw [← hwe, add_assoc]
        by_cases hr0 : algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' = 0
        · rw [hr0, add_zero]; exact pow_ne_zero 2 hy
        · exact (frOrd_add_of_lt (pow_ne_zero 2 hy) hr0 (by have := hrest_ge hr0; omega)).1
      have hpow_ge : ∀ n : ℕ, ∀ h : x' ^ n ≠ 0, 0 ≤ frOrd h := fun n h => by
        cases n with
        | zero =>
          have : frOrd h = 0 := frOrd_unique h (k := 0) (u := 1) one_ne_zero (by simp)
          omega
        | succ m =>
          have hx : x' ≠ 0 := fun h0 => h (by simp [h0, pow_succ])
          have := frOrd_pow hx (m + 1); have := hx_int hx
          obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero (m + 1) hx)).choose_spec
          have ho : frOrd h = frOrd (pow_ne_zero (m + 1) hx) := frOrd_unique h hu eu
          rw [ho, frOrd_pow hx (m + 1)]; positivity
      have hrhs_ge : 0 ≤ frOrd hrhs_ne :=
        frOrd_add_ge (frOrd_add_ge (frOrd_add_ge (hpow_ge 3)
          (hcx_ge W.a₂ _ 0 (hpow_ge 2))) (hcx_ge W.a₄ _ 0 hx_int))
          (fun h6 => by rw [hordC W.a₆ h6]) hrhs_ne
      have heq_ord : frOrd hrhs_ne = 2 * frOrd hy := by
        rw [← hlhs]
        obtain ⟨u, hu, eu⟩ := (frFactor hrhs_ne).choose_spec
        exact (frOrd_unique _ hu (by rw [← add_assoc, hwe]; exact eu)).symm
      omega
    obtain ⟨sx, hsx, _⟩ := exists_ps_of_frOrd_nonneg hx_int
    obtain ⟨sy, hsy, _⟩ := exists_ps_of_frOrd_nonneg hy_int
    exact ⟨sx, sy, hsx, hsy⟩
  · right
    push Not at hx_int
    obtain ⟨hx, hxo_neg⟩ := hx_int
    let a : ℤ := -frOrd hx
    have ha_pos : 1 ≤ a := by omega

    have hrhs_rest : ∀ h : algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' +
        algebraMap K L W.a₆ ≠ 0, -2 * a ≤ frOrd h := fun h =>
      frOrd_add_ge (frOrd_add_ge
        (hcx_ge W.a₂ _ (-2 * a) fun h2 => by
          obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero 2 hx)).choose_spec
          have ho : frOrd h2 = frOrd (pow_ne_zero 2 hx) := frOrd_unique h2 hu eu
          rw [ho, frOrd_pow hx 2]; omega)
        (hcx_ge W.a₄ _ (-2 * a) fun _ => by omega))
        (fun h6 => by rw [hordC W.a₆ h6]; omega) h
    have hx3o : frOrd (pow_ne_zero 3 hx) = -3 * a := by rw [frOrd_pow hx 3]; omega
    have hrhs_spec : ∃ hr : x' ^ 3 + algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' +
        algebraMap K L W.a₆ ≠ 0, frOrd hr = -3 * a := by
      let rest := algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' + algebraMap K L W.a₆
      have hrew : x' ^ 3 + algebraMap K L W.a₂ * x' ^ 2 + algebraMap K L W.a₄ * x' +
          algebraMap K L W.a₆ = x' ^ 3 + rest := by simp only [rest]; ring
      by_cases hr0 : rest = 0
      · refine ⟨by rw [hrew, hr0, add_zero]; exact pow_ne_zero 3 hx, ?_⟩
        obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero 3 hx)).choose_spec
        exact (frOrd_unique _ hu (by rw [hrew, hr0, add_zero]; exact eu)).trans hx3o
      · have hlt : frOrd (pow_ne_zero 3 hx) < frOrd hr0 := by
          have := hrhs_rest hr0; omega
        obtain ⟨hs, hso⟩ := frOrd_add_of_lt (pow_ne_zero 3 hx) hr0 hlt
        refine ⟨hrew ▸ hs, ?_⟩
        obtain ⟨u, hu, eu⟩ := (frFactor hs).choose_spec
        exact (frOrd_unique _ hu (hrew.trans eu)).trans ((hso hs).trans hx3o)
    obtain ⟨hrhs, hrhso⟩ := hrhs_spec
    have hy : y' ≠ 0 := fun hy0 => hrhs (by simp [← hwe, hy0])
    let b : ℤ := -frOrd hy
    have h2b_3a : 2 * b = 3 * a := by
      have hlhs : y' ^ 2 + algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' ≠ 0 :=
        hwe.symm ▸ hrhs
      have hlhso : frOrd hlhs = -3 * a := by
        obtain ⟨u, hu, eu⟩ := (frFactor hrhs).choose_spec
        exact (frOrd_unique hlhs hu (hwe.trans eu)).trans hrhso
      have hge : min (-2 * b) (min (-(a + b)) (-b)) ≤ -3 * a := by
        rw [← hlhso]
        refine frOrd_add_ge (frOrd_add_ge (fun h2 => ?_) (fun h1 => ?_)) (fun h3 => ?_) hlhs
        · obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero 2 hy)).choose_spec
          have ho : frOrd h2 = frOrd (pow_ne_zero 2 hy) := frOrd_unique h2 hu eu
          rw [ho, frOrd_pow hy 2]; omega
        · have ha1 : algebraMap K L W.a₁ * x' ≠ 0 := left_ne_zero_of_mul h1
          rw [frOrd_mul ha1 hy, frOrd_mul (left_ne_zero_of_mul ha1) hx, hordC]; omega
        · rw [frOrd_mul (left_ne_zero_of_mul h3) hy, hordC]; omega
      have hb_pos : 2 * b ≥ 3 * a := by omega
      by_contra hne
      have hgt : 2 * b > 3 * a := by omega

      let lrest := algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y'
      have hlrest_ge : ∀ h : lrest ≠ 0, min (-(a + b)) (-b) ≤ frOrd h := fun h =>
        frOrd_add_ge
          (fun h1 => by
            have ha1 : algebraMap K L W.a₁ * x' ≠ 0 := left_ne_zero_of_mul h1
            rw [frOrd_mul ha1 hy, frOrd_mul (left_ne_zero_of_mul ha1) hx, hordC]; omega)
          (fun h3 => by rw [frOrd_mul (left_ne_zero_of_mul h3) hy, hordC]; omega) h
      have hy2o : frOrd (pow_ne_zero 2 hy) = -2 * b := by rw [frOrd_pow hy 2]; omega
      have hlhso2 : frOrd hlhs = -2 * b := by
        have hrew : y' ^ 2 + algebraMap K L W.a₁ * x' * y' + algebraMap K L W.a₃ * y' =
            y' ^ 2 + lrest := by simp only [lrest]; ring
        by_cases h0 : lrest = 0
        · obtain ⟨u, hu, eu⟩ := (frFactor (pow_ne_zero 2 hy)).choose_spec
          exact (frOrd_unique hlhs hu (by rw [hrew, h0, add_zero]; exact eu)).trans hy2o
        · obtain ⟨hs, hso⟩ := frOrd_add_of_lt (pow_ne_zero 2 hy) h0
            (by have := hlrest_ge h0; omega)
          obtain ⟨u, hu, eu⟩ := (frFactor hs).choose_spec
          exact (frOrd_unique hlhs hu (hrew.trans eu)).trans ((hso hs).trans hy2o)
      omega
    have hfr_f : frOrd (div_ne_zero (neg_ne_zero.mpr hx) hy) = b - a := by
      have hnxo : frOrd (neg_ne_zero.mpr hx) = -a := by
        obtain ⟨u, hu, eu⟩ := (frFactor hx).choose_spec
        refine frOrd_unique _ (u := -u) (by simpa using hu) ?_
        have hxeq : x' = ι pX ^ (-a) * ι u := by
          have hna : -a = frOrd hx := by simp [a]
          rw [hna]; exact eu
        rw [map_neg, mul_neg, ← hxeq]
      rw [frOrd_div (neg_ne_zero.mpr hx) hy, hnxo]; omega
    have hba_pos : 1 ≤ b - a := by omega
    have hge1 : ∀ h : -x' / y' ≠ 0, 1 ≤ frOrd h := fun h => by
      obtain ⟨u, hu, eu⟩ := (frFactor (div_ne_zero (neg_ne_zero.mpr hx) hy)).choose_spec
      have ho : frOrd h = frOrd (div_ne_zero (neg_ne_zero.mpr hx) hy) := frOrd_unique h hu eu
      omega
    obtain ⟨f, hf_eq, hf_cc⟩ := exists_ps_of_frOrd_nonneg (fun h => by have := hge1 h; omega)
    have hf0 : pCC f = 0 := hf_cc hge1
    have hf_ne : f ≠ 0 := fun hk =>
      div_ne_zero (neg_ne_zero.mpr hx) hy (by rw [← hf_eq, hk, map_zero])

    have hn1y_ge : ∀ h : -1 / y' ≠ 0, 1 ≤ frOrd h := fun h => by
      have hn1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hn1o : frOrd hn1 = 0 := frOrd_unique hn1 (k := 0) (u := -1) (by simp) (by simp)
      obtain ⟨u, hu, eu⟩ := (frFactor (div_ne_zero hn1 hy)).choose_spec
      have ho : frOrd h = frOrd (div_ne_zero hn1 hy) := frOrd_unique h hu eu
      rw [ho, frOrd_div hn1 hy, hn1o]; omega
    obtain ⟨wf, hwf_eq, hwf_cc⟩ := exists_ps_of_frOrd_nonneg (fun h => by have := hn1y_ge h; omega)
    have hwf0 : pCC wf = 0 := hwf_cc hn1y_ge
    have hy'_eq : y' = -1 / ι wf := by
      have hwf_ne : ι wf ≠ 0 := by rw [hwf_eq]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy
      rw [hwf_eq]; field_simp [hy]
    have hx'_eq : x' = ι f / ι wf := by
      have hwf_ne : ι wf ≠ 0 := by rw [hwf_eq]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy
      rw [hf_eq, hwf_eq]; field_simp [hy]
    have hwf_sub : wf = pSb f (wW W) := by
      have hwf_ne : ι wf ≠ 0 := by rw [hwf_eq]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy
      have hwf_fix : wf = f ^ 3 + pC W.a₁ * f * wf + pC W.a₂ * f ^ 2 * wf +
          pC W.a₃ * wf ^ 2 + pC W.a₄ * f * wf ^ 2 +
          pC W.a₆ * wf ^ 3 := by
        apply frInj (PowerSeries K) L
        have hC : ∀ c : K, algebraMap (PowerSeries K) L (pC c) =
            algebraMap K L c := fun _ => rfl
        simp only [map_add, map_mul, map_pow]
        rw [hC, hC, hC, hC, hC]
        rw [hx'_eq, hy'_eq] at hwe
        dsimp only [ι] at hwe hwf_ne ⊢
        field_simp [hwf_ne] at hwe
        linear_combination hwe
      let wf' : PowerSeries K := pSb f (wW W)
      have hwf'0 : pCC wf' = 0 :=
        cc_sub0 hf0 (cc_wW W)
      have hwf'_fix := sub_wW_eq W hf0
      let q : PowerSeries K := pC W.a₁ * f + pC W.a₂ * f ^ 2 +
        pC W.a₃ * (wf + wf') + pC W.a₄ * f * (wf + wf') +
        pC W.a₆ * (wf ^ 2 + wf * wf' + wf' ^ 2)
      have hq0 : pCC q = 0 := by
        simp only [q, map_add, map_mul, sq, hf0, hwf0, hwf'0, mul_zero, add_zero]
      have h1q : (wf - wf') * (1 - q) = 0 := by
        change wf' = f ^ 3 + pC W.a₁ * f * wf' + pC W.a₂ * f ^ 2 * wf' +
          pC W.a₃ * wf' ^ 2 + pC W.a₄ * f * wf' ^ 2 +
          pC W.a₆ * wf' ^ 3 at hwf'_fix
        simp only [q]; linear_combination hwf_fix - hwf'_fix
      have := congr_arg (· * gInv q) h1q
      rw [mul_assoc, geomInvOneSub_mul hq0, mul_one, zero_mul] at this
      exact sub_eq_zero.mp this
    exact ⟨f, hf0, hf_ne, hy, hf_eq, by rwa [← hwf_sub], by rwa [← hwf_sub]⟩

private lemma subst_one_inj {K : Type*} [Field K] {g : PowerSeries K}
    (hg0 : pCC g = 0) (hg1 : g ≠ 0) :
    Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ : Unit => hg0)) := by
  intro a b hab
  have hhs1 := MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ : Unit => hg0
  have hab' : (pSb g a : PowerSeries K) = pSb g b :=
    (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhs1) a).symm.trans
      (hab.trans (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhs1) b))
  clear hab; rename' hab' => hab
  have hdiff : (pSb g (a - b) : PowerSeries K) = 0 := by
    rw [subst_map_sub hg0]; exact sub_eq_zero.mpr hab
  by_contra hne
  obtain ⟨p, hu, hfac⟩ := psFactor (sub_ne_zero.mpr hne)
  rw [hfac, subst_map_mul hg0, subst_map_pow hg0,
    PowerSeries.subst_X (hasSubst_of_cc hg0)] at hdiff
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact pow_ne_zero p.1 hg1 h1
  · have : pCC (pSb g p.2 : PowerSeries K) =
        pCC p.2 := by
      change mCf 0 (pSb g p.2) = _
      rw [coeff_subst_eq_sum hg0]
      simp [pCf0]
    rw [h2, map_zero] at this; exact hu this.symm

private lemma formalPt_dbl {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) :
    let hz0 : pCC (pX : PowerSeries K) = 0 := by simp
    let hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
    let hd2_cc : pCC (iFE W 2) = 0 :=
      (iFE_spec W hW 2).1.1
    let hd2_ne : (iFE W 2 : PowerSeries K) ≠ 0 := fun hk => (two_ne_zero (α := K))
      (by simpa [hk] using (iFE_spec W hW 2).2.symm)
    fPt W hW hz0 hz_ne + fPt W hW hz0 hz_ne = fPt W hW hd2_cc hd2_ne := by
  let R := PowerSeries K
  have hz0 : pCC (pX : R) = 0 := by simp
  have hz_ne : (pX : R) ≠ 0 := PowerSeries.X_ne_zero
  let d2 : R := iFE W 2
  have hd2_spec := iFE_spec W hW 2
  have hd2_cc : pCC d2 = 0 := hd2_spec.1.1
  have hd2_ne : d2 ≠ 0 := fun hk => (two_ne_zero (α := K)) <| by
    have hc : pCf 1 d2 = (2 : K) := by simpa using hd2_spec.2
    rw [hk, map_zero] at hc; exact hc.symm
  change fPt W hW hz0 hz_ne + fPt W hW hz0 hz_ne = fPt W hW hd2_cc hd2_ne
  let X₀ : MvPowerSeries (Fin 2) K := mX 0
  let X₁ : MvPowerSeries (Fin 2) K := mX 1
  have hX₀ : mCC X₀ = 0 := by simp [X₀]
  have hX₁ : mCC X₁ = 0 := by simp [X₁]
  have hX₀_ne : X₀ ≠ 0 := fun hc => (one_ne_zero (α := K))
    (by simpa [X₀, MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
  have hX₁_ne : X₁ ≠ 0 := fun hc => (one_ne_zero (α := K))
    (by simpa [X₁, MvPowerSeries.coeff_X] using
      (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
  obtain ⟨hi10, hi1_ne, hneg1⟩ := formalPt_neg W hW hX₁ hX₁_ne
  have hinj1 : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair hX₀ hi10)) := by
    have hinv_inv : (pSb (fInv W) (fInv W) : R) = pX := by
      obtain ⟨a0, a1, g1⟩ := formalPt_neg W hW hz0 hz_ne
      obtain ⟨b0, b1, g2⟩ := formalPt_neg W hW a0 a1
      have := formalPt_eq_of_x_div_y W hW b0 b1 hz0 hz_ne (by rw [← g2, ← g1, neg_neg])
      rwa [PowerSeries.X_subst] at this
    refine subst_pair_inj_of_equiv hX₀ hi10
      ![X₀, pSb X₁ (fInv W)]
      (fun j => by fin_cases j <;> assumption)
      (MvPowerSeries.subst_X (mhs_pair hX₀ hi10) 0) ?_
    have hhs := mhs_pair hX₀ hi10
    change mSb ![X₀, pSb X₁ (fInv W)]
      (mSb (fun _ : Unit => X₁) (fInv W)) = X₁
    rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc hX₁)) hhs]
    change pSb (mSb _ X₁) (fInv W) = X₁
    have h1x : mSb ![X₀, pSb X₁ (fInv W)] X₁ =
        pSb X₁ (fInv W) := MvPowerSeries.subst_X hhs 1
    rw [h1x, ← PowerSeries.subst_comp_subst_apply (hasSubst_of_cc (cc_fInv W))
        (hasSubst_of_cc hX₁), hinv_inv, PowerSeries.subst_X (hasSubst_of_cc hX₁)]
  let u₀ := FGL W
  let u₁ := mSb ![X₀, pSb X₁ (fInv W)] (FGL W)
  have hu₀0 := cc_fgl W
  have hu₁0 := cc_msub0 hX₀ hi10 hu₀0

  have hinj_u : Function.Injective (MvPowerSeries.substAlgHom (R := K) (mhs_pair hu₀0 hu₁0)) := by
    intro f g hfg
    have hdiff : mSb ![u₀, u₁] (f - g) = 0 :=
      (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) (mhs_pair hu₀0 hu₁0)) (f - g)).symm.trans
        (by rw [map_sub]; exact sub_eq_zero.mpr hfg)
    by_contra hne
    have hex : ∃ m : ℕ, ∃ d : Fin 2 →₀ ℕ, (d.sum fun _ k => k) = m ∧
        mCf d (f - g) ≠ 0 := by
      by_contra hc; push Not at hc; apply hne; apply sub_eq_zero.mp; ext d; exact hc _ d rfl
    obtain ⟨m, hm_spec, hvan⟩ : ∃ m : ℕ,
        (∃ d : Fin 2 →₀ ℕ, (d.sum fun _ k => k) = m ∧ mCf d (f - g) ≠ 0) ∧
        (∀ d : Fin 2 →₀ ℕ, (d.sum fun _ k => k) < m → mCf d (f - g) = 0) :=
      ⟨Nat.find hex, Nat.find_spec hex,
        fun d hd => not_not.mp fun hk => Nat.find_min hex hd ⟨d, rfl, hk⟩⟩

    have hu₀_lin : mCf (fSg 0 1) u₀ = 1 ∧
        mCf (fSg 1 1) u₀ = 1 :=
      ⟨cf_sg_fgl W 0, cf_sg_fgl W 1⟩
    have hu₁_lin : mCf (fSg 0 1) u₁ = 1 ∧
        mCf (fSg 1 1) u₁ = -1 := by
      constructor
      · rw [coeff_mvSubst_pair_eq_sum hX₀ hi10]
        have : ((fSg (0 : Fin 2) 1 : Fin 2 →₀ ℕ).sum fun _ k => k) = 1 := by simp
        rw [this, Finset.sum_eq_single (1, 0)]
        · simp [cf_sg_fgl W 0, X₀, MvPowerSeries.coeff_X]
        · intro p hp hne'
          simp only [Finset.mem_product, Finset.mem_range] at hp
          rcases p with ⟨a, b⟩
          have hab : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
            rcases a with _ | _ | a
            · rcases b with _ | _ | b
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact absurd hp.2 (by linarith)
            · rcases b with _ | _ | b
              · exact absurd rfl hne'
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact absurd hp.2 (by linarith)
            · exact absurd hp.1 (by linarith)
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [mCf0, hu₀0]
          · simp only [pow_zero, pow_one, one_mul]
            rw [coeff_subst_eq_sum hX₁]
            refine (mul_eq_zero.mpr <| Or.inr <| Finset.sum_eq_zero fun k _ => ?_)
            rw [MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
            intro hk; have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hk; simp at this
          · simp only [pow_one]
            refine mul_eq_zero.mpr (Or.inr ?_)
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun q hq => ?_
            have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            by_cases hq1 : q.1 = 0
            · rw [hq1, mCf0, hX₀, zero_mul]
            · have hq2 : q.2 = 0 := by
                ext j; have := congr_arg (fun d : Fin 2 →₀ ℕ => d j) hqs
                have e0 : q.1 0 + q.2 0 = 1 := by
                  simpa [Finsupp.single_apply] using congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hqs
                have e1 : q.1 1 + q.2 1 = 0 := by
                  simpa [Finsupp.single_apply] using congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hqs
                by_cases hq10 : q.1 0 = 0
                · exfalso; apply hq1; ext i; rw [Finsupp.coe_zero, Pi.zero_apply]
                  fin_cases i
                  · exact hq10
                  · exact Nat.eq_zero_of_add_eq_zero_right e1
                · have hp0 : 1 ≤ q.1 0 := Nat.pos_of_ne_zero hq10
                  rw [Finsupp.coe_zero, Pi.zero_apply]
                  fin_cases j
                  · change q.2 0 = 0; linarith
                  · exact Nat.eq_zero_of_add_eq_zero_left e1
              rw [hq2, mCf0, hi10, mul_zero]
        · simp
      · rw [coeff_mvSubst_pair_eq_sum hX₀ hi10]
        have : ((fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ).sum fun _ k => k) = 1 := by simp
        rw [this, Finset.sum_eq_single (0, 1)]
        · simp only [Finsupp.single_zero, zero_add, pow_zero, pow_one, one_mul,
            cf_sg_fgl W 1]
          rw [coeff_subst_eq_sum hX₁]
          have : ((fSg (1 : Fin 2) 1 : Fin 2 →₀ ℕ).sum fun _ k => k) = 1 := by simp
          rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
            pCf0, cc_fInv,
            coeff_one_formalInv]
          simp [X₁, MvPowerSeries.coeff_X]
        · intro p hp hne'
          simp only [Finset.mem_product, Finset.mem_range] at hp
          rcases p with ⟨a, b⟩
          have hab : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
            rcases a with _ | _ | a
            · rcases b with _ | _ | b
              · exact Or.inl ⟨rfl, rfl⟩
              · exact absurd rfl hne'
              · exact absurd hp.2 (by linarith)
            · rcases b with _ | _ | b
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact absurd hp.2 (by linarith)
            · exact absurd hp.1 (by linarith)
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [mCf0, hu₀0]
          · simp [X₀, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]
          · simp only [pow_one]
            refine mul_eq_zero.mpr (Or.inr ?_)
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun q hq => ?_
            have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            by_cases hq1 : q.1 = 0
            · rw [hq1, mCf0, hX₀, zero_mul]
            · have hq2 : q.2 = 0 := by
                have e0 := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hqs
                have e1 := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hqs
                simp only [Finsupp.add_apply] at e0 e1
                by_cases hq11 : q.1 1 = 0
                · exfalso; apply hq1; ext i; fin_cases i <;> simp_all
                · simp only [Finsupp.single_apply] at e0 e1
                  have e0' : q.1 0 + q.2 0 = 0 := by simpa using e0
                  have e1' : q.1 1 + q.2 1 = 1 := by simpa using e1
                  have hp1 : 1 ≤ q.1 1 := Nat.pos_of_ne_zero hq11
                  ext j; rw [Finsupp.coe_zero, Pi.zero_apply]
                  fin_cases j
                  · exact Nat.eq_zero_of_add_eq_zero_left e0'
                  · change q.2 1 = 0; linarith
              rw [hq2, mCf0, hi10, mul_zero]
        · simp

    have hhom_pow : ∀ (a b : ℕ) (d : Fin 2 →₀ ℕ), (d.sum fun _ k => k) = a + b →
        mCf d (u₀ ^ a * u₁ ^ b) =
          mCf d ((X₀ + X₁) ^ a * (X₀ - X₁) ^ b) := by
      have h1step : ∀ (v w : MvPowerSeries (Fin 2) K),
          mCC v = 0 → mCC w = 0 →
          (∀ i : Fin 2, mCf (fSg i 1) v =
            mCf (fSg i 1) w) →
          ∀ (n : ℕ) (d : Fin 2 →₀ ℕ), (d.sum fun _ k => k) = n →
            mCf d (v ^ n) = mCf d (w ^ n) := by
        intro v w hv0 hw0 hvw n
        induction n with
        | zero =>
          intro d hd
          have hd0 : d = 0 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
            have hd' : d 0 + d 1 = 0 := hd
            ext i; rw [Finsupp.coe_zero, Pi.zero_apply]
            fin_cases i
            · exact Nat.eq_zero_of_add_eq_zero_right hd'
            · exact Nat.eq_zero_of_add_eq_zero_left hd'
          rw [hd0, pow_zero, pow_zero]
        | succ n ihn =>
          intro d hd
          rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          have hqdeg : (q.1.sum fun _ k => k) + (q.2.sum fun _ k => k) = n + 1 := by
            rw [← hqs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hd; exact hd
          by_cases hq20 : (q.2.sum fun _ k => k) = 0
          · have : q.2 = 0 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hq20
              have hd' : q.2 0 + q.2 1 = 0 := hq20
              ext i; rw [Finsupp.coe_zero, Pi.zero_apply]
              fin_cases i
              · exact Nat.eq_zero_of_add_eq_zero_right hd'
              · exact Nat.eq_zero_of_add_eq_zero_left hd'
            rw [this, mCf0, mCf0, hv0, hw0,
              mul_zero, mul_zero]
          · by_cases hq21 : (q.2.sum fun _ k => k) = 1
            · have hq2s : q.2 = fSg 0 1 ∨ q.2 = fSg 1 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hq21
                by_cases h : q.2 0 = 1
                · left; ext i; fin_cases i <;> simp <;> omega
                · right; ext i; fin_cases i <;> simp <;> omega
              rw [ihn q.1 (by omega)]
              rcases hq2s with hq2 | hq2 <;> rw [hq2, hvw]
            · rw [mvCoeff_pow_zero_deg hv0 (show (q.1.sum fun _ k => k) < n by omega),
                mvCoeff_pow_zero_deg hw0 (show (q.1.sum fun _ k => k) < n by omega),
                zero_mul, zero_mul]
      intro a b d hd
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hqdeg : (q.1.sum fun _ k => k) + (q.2.sum fun _ k => k) = a + b := by
        rw [← hqs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hd; exact hd
      by_cases h1 : (q.1.sum fun _ k => k) < a
      · rw [mvCoeff_pow_zero_deg hu₀0 h1, mvCoeff_pow_zero_deg (by simp [X₀, X₁]) h1,
          zero_mul, zero_mul]
      · by_cases h2 : (q.2.sum fun _ k => k) < b
        · rw [mvCoeff_pow_zero_deg hu₁0 h2, mvCoeff_pow_zero_deg (by simp [X₀, X₁]) h2,
            mul_zero, mul_zero]
        · rw [h1step u₀ (X₀ + X₁) hu₀0 (by simp [X₀, X₁])
              (fun i => by fin_cases i <;> simp [hu₀_lin, X₀, X₁, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff])
              a q.1 (by omega),
            h1step u₁ (X₀ - X₁) hu₁0 (by simp [X₀, X₁])
              (fun i => by fin_cases i <;> simp [hu₁_lin, X₀, X₁, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff])
              b q.2 (by omega)]

    let Pm : MvPowerSeries (Fin 2) K :=
      ∑ k ∈ Finset.range (m + 1),
        mC (mCf
          (fSg 0 k + fSg 1 (m - k)) (f - g)) *
          X₀ ^ k * X₁ ^ (m - k)
    have hPm_sub : mSb ![X₀ + X₁, X₀ - X₁] Pm = 0 := by
      have hhs' := mhs_pair (show mCC (X₀ + X₁) = 0 by simp [X₀, X₁])
        (show mCC (X₀ - X₁) = 0 by simp [X₀, X₁])
      have hlin : mSb ![X₀ + X₁, X₀ - X₁] Pm =
          ∑ k ∈ Finset.range (m + 1),
            mC (mCf
              (fSg 0 k + fSg 1 (m - k)) (f - g)) *
              (X₀ + X₁) ^ k * (X₀ - X₁) ^ (m - k) := by
        rw [← MvPowerSeries.coe_substAlgHom hhs']; simp only [Pm, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hC := (MvPowerSeries.substAlgHom (R := K) hhs').commutes
          (mCf (fSg 0 k + fSg 1 (m - k)) (f - g))
        rw [show (MvPowerSeries.substAlgHom (R := K) hhs') (mC _) = mC _ from hC]
        simp only [MvPowerSeries.coe_substAlgHom, X₀, X₁, MvPowerSeries.subst_X hhs']; rfl
      rw [hlin]; ext d
      by_cases hdm : (d.sum fun _ k => k) = m
      · have h0d := congr_arg (mCf d) hdiff
        rw [map_zero, coeff_mvSubst_pair_eq_sum hu₀0 hu₁0, hdm] at h0d
        rw [map_zero, map_sum, ← h0d]
        symm

        have hfilt : ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
            mCf (fSg 0 p.1 + fSg 1 p.2) (f - g) *
              mCf d (u₀ ^ p.1 * u₁ ^ p.2) =
            ∑ k ∈ Finset.range (m + 1),
              mCf (fSg 0 k + fSg 1 (m - k)) (f - g) *
                mCf d ((X₀ + X₁) ^ k * (X₀ - X₁) ^ (m - k)) := by
          let embk : ℕ ↪ ℕ × ℕ := ⟨fun k => (k, m - k), fun a b h => (Prod.mk.inj h).1⟩
          rw [← Finset.sum_subset (s₁ := (Finset.range (m + 1)).map embk)
            (fun p hp => by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
              have hk' : k < m + 1 := Finset.mem_range.mp hk; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨hk', Nat.lt_succ_of_le (Nat.sub_le m k)⟩)]
          · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            congr 1; exact hhom_pow k (m - k) d (by omega)
          · intro p hp hnot
            simp only [Finset.mem_product, Finset.mem_range, Finset.mem_map, not_exists,
              not_and, embk] at hp hnot
            by_cases hlt' : p.1 + p.2 < m
            · rw [hvan _ (by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; simpa using hlt'),
                zero_mul]
            · by_cases hgt' : m < p.1 + p.2
              · refine mul_eq_zero.mpr (Or.inr ?_)
                rw [MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun q hq => ?_
                have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                have hqd : (q.1.sum fun _ r => r) + (q.2.sum fun _ r => r) = m := by
                  rw [← hqs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdm
                  exact hdm
                by_cases hq1 : (q.1.sum fun _ r => r) < p.1
                · rw [mvCoeff_pow_zero_deg hu₀0 hq1, zero_mul]
                · rw [mvCoeff_pow_zero_deg hu₁0 (by omega), mul_zero]
              · exfalso; exact hnot p.1 hp.1 (Prod.ext rfl (Nat.eq_sub_of_add_eq' (le_antisymm (not_lt.mp hgt') (not_lt.mp hlt'))).symm)
        rw [hfilt]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc, MvPowerSeries.coeff_C_mul]
      · rw [map_zero, map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [mul_assoc, MvPowerSeries.coeff_C_mul]
        refine mul_eq_zero.mpr (Or.inr ?_)
        have hhom_lin : ∀ (n : ℕ) (s : K) (e : Fin 2 →₀ ℕ),
            (e.sum fun _ r => r) ≠ n →
            mCf e ((X₀ + mC s * X₁) ^ n) = 0 := by
          intro n s
          induction n with
          | zero =>
            intro e he; rw [pow_zero, MvPowerSeries.coeff_one, if_neg]
            intro h0; subst h0; simp at he
          | succ n ihn =>
            intro e he; rw [pow_succ, MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun q hq => ?_
            have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            have hqd : (q.1.sum fun _ r => r) + (q.2.sum fun _ r => r) =
                (e.sum fun _ r => r) := by
              rw [← hqs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
            by_cases hq2 : (q.2.sum fun _ r => r) = 1
            · rw [ihn q.1 (by omega), zero_mul]
            · have : mCf q.2 (X₀ + mC s * X₁) = 0 := by
                rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
                  MvPowerSeries.coeff_X, if_neg, if_neg, mul_zero, add_zero]
                · intro h1; rw [h1] at hq2; simp at hq2
                · intro h0; rw [h0] at hq2; simp at hq2
              rw [this, mul_zero]
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        have hqd : (q.1.sum fun _ r => r) + (q.2.sum fun _ r => r) = (d.sum fun _ r => r) := by
          rw [← hqs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        by_cases hq1 : (q.1.sum fun _ r => r) = k
        · have : X₀ - X₁ = X₀ + mC (-1 : K) * X₁ := by simp [sub_eq_add_neg]
          rw [this, hhom_lin (m - k) (-1) q.2 (by omega), mul_zero]
        · have : X₀ + X₁ = X₀ + mC (1 : K) * X₁ := by simp
          rw [this, hhom_lin k 1 q.1 hq1, zero_mul]

    have h2 : (2 : K) ≠ 0 := two_ne_zero
    let half : MvPowerSeries (Fin 2) K := mC (2 : K)⁻¹
    have hinv_lin := subst_pair_inj_of_equiv
      (show mCC (X₀ + X₁) = 0 by simp [X₀, X₁])
      (show mCC (X₀ - X₁) = 0 by simp [X₀, X₁])
      ![half * (X₀ + X₁), half * (X₀ - X₁)]
      (fun j => by fin_cases j <;> simp [X₀, X₁])
      (by
        have hhs2 := mhs_pair
          (show mCC (half * (X₀ + X₁)) = 0 by simp [X₀, X₁])
          (show mCC (half * (X₀ - X₁)) = 0 by simp [X₀, X₁])
        rw [← MvPowerSeries.coe_substAlgHom hhs2, map_add, MvPowerSeries.coe_substAlgHom,
          MvPowerSeries.subst_X hhs2 0, MvPowerSeries.subst_X hhs2 1]
        have : half * (X₀ + X₁) + half * (X₀ - X₁) = mC ((2 : K)⁻¹ * 2) * X₀ := by
          simp only [half, map_mul, map_ofNat]; ring
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [this, inv_mul_cancel₀ h2, map_one, one_mul])
      (by
        have hhs2 := mhs_pair
          (show mCC (half * (X₀ + X₁)) = 0 by simp [X₀, X₁])
          (show mCC (half * (X₀ - X₁)) = 0 by simp [X₀, X₁])
        rw [← MvPowerSeries.coe_substAlgHom hhs2, map_sub, MvPowerSeries.coe_substAlgHom,
          MvPowerSeries.subst_X hhs2 0, MvPowerSeries.subst_X hhs2 1]
        have : half * (X₀ + X₁) - half * (X₀ - X₁) = mC ((2 : K)⁻¹ * 2) * X₁ := by
          simp only [half, map_mul, map_ofNat]; ring
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [this, inv_mul_cancel₀ h2, map_one, one_mul])
    have hPm0 : Pm = 0 := hinv_lin (by
      rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hPm_sub)
    obtain ⟨d₀, hd₀, hcd₀⟩ := hm_spec
    have hd₀_sum : d₀ 0 + d₀ 1 = m := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd₀; exact hd₀
    have h0c := congr_arg (mCf d₀) hPm0
    rw [map_zero, map_sum, Finset.sum_eq_single (d₀ 0)] at h0c
    · have hd₀_eq : fSg 0 (d₀ 0) + fSg 1 (m - d₀ 0) = d₀ := by
        ext i; (fin_cases i <;> simp); omega
      have hmon : mCf d₀ (X₀ ^ d₀ 0 * X₁ ^ (m - d₀ 0)) = 1 := by
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
          (fSg 0 (d₀ 0), fSg 1 (m - d₀ 0))]
        · simp [X₀, X₁, MvPowerSeries.coeff_X_pow]
        · intro q hq hne'
          rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow]
          split_ifs with g1 g2
          · exact absurd (Prod.ext g1 g2) hne'
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd₀_eq) hn
      rw [mul_assoc, MvPowerSeries.coeff_C_mul, hmon, mul_one, hd₀_eq] at h0c
      exact hcd₀ h0c
    · intro k _ hk
      rw [mul_assoc, MvPowerSeries.coeff_C_mul]
      refine mul_eq_zero.mpr (Or.inr ?_)
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow]
      split_ifs with g1 g2
      · exfalso; apply hk
        have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hqs
        simp [g1, g2] at this; exact this
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega

  have e_p := formalPt_add_pair W hW
  have e_m := formalPt_add_of_indep W hW hX₀ hi10 hinj1
  have e_u := formalPt_add_of_indep W hW hu₀0 hu₁0 hinj_u

  have hFu : mSb ![u₀, u₁] (FGL W) =
      pSb X₀ d2 := by
    have hF_inv : mSb ![X₁, pSb X₁ (fInv W)]
        (FGL W) = 0 := by
      have h1 := fgl_assoc W hW

      have hf1 : IsFormalGroupEnd (FGL W) (pX : R) :=
        fge_id W
      have hf2 : IsFormalGroupEnd (FGL W) (fInv W) :=
        fge_fInv W hW
      obtain ⟨hsum_end, hsum_c1⟩ := fge_fadd W hW hf1 hf2
      rw [PowerSeries.coeff_one_X, coeff_one_formalInv, add_neg_cancel] at hsum_c1
      have hsum0 : mSb ![(pX : R), fInv W]
          (FGL W) = 0 :=
        fge_eq_cf1 W hsum_end (fge_zero W hW)
          (by simp [hsum_c1])
      have hs : mSb (fun _ : Unit => X₁)
          (mSb ![(pX : R), fInv W] (FGL W)) = 0 := by
        have h0 := congr_arg (PowerSeries.substAlgHom (S := K) (hasSubst_of_cc hX₁)) hsum0
        rw [map_zero, PowerSeries.coe_substAlgHom] at h0; exact h0
      rw [MvPowerSeries.subst_comp_subst_apply
          (mhs_pair hz0 (cc_fInv W))
          (PowerSeries.HasSubst.const (hasSubst_of_cc hX₁))] at hs
      refine (congr_fun (congr_arg mSb ?_) (FGL W)).trans hs
      funext j; fin_cases j
      · exact (PowerSeries.subst_X (hasSubst_of_cc hX₁)).symm
      · rfl

    let F := FGL W
    have hF0 := cc_fgl W
    have hassoc : ∀ (x y z : MvPowerSeries (Fin 2) K),
        mCC x = 0 → mCC y = 0 →
        mCC z = 0 →
        mSb ![mSb ![x, y] F, z] F =
          mSb ![x, mSb ![y, z] F] F := fun x y z hx hy hz => by
      have hhs : mHS ![x, y, z] :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> assumption
      have hsub : ∀ u v : MvPowerSeries (Fin 3) K,
          mCC u = 0 → mCC v = 0 →
          mSb ![x, y, z] (mSb ![u, v] F) =
            mSb ![mSb ![x, y, z] u,
              mSb ![x, y, z] v] F := fun u v hu hv => by
        rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hu hv) hhs]
        congr 1; ext i; fin_cases i <;> rfl
      have h := congr_arg (mSb ![x, y, z]) (fgl_assoc W hW)
      have hX3 : ∀ i : Fin 3, mCC
          (mX (R := K) i) = 0 := fun _ => by simp
      rw [hsub _ _ (cc_msub0 (hX3 0) (hX3 1) hF0) (hX3 2),
        hsub _ _ (hX3 0) (hX3 1),
        hsub _ _ (hX3 0) (cc_msub0 (hX3 1) (hX3 2) hF0),
        hsub _ _ (hX3 1) (hX3 2),
        MvPowerSeries.subst_X hhs 0, MvPowerSeries.subst_X hhs 1,
        MvPowerSeries.subst_X hhs 2] at h
      exact h
    have hcomm : ∀ (x y : MvPowerSeries (Fin 2) K),
        mCC x = 0 → mCC y = 0 →
        mSb ![x, y] F = mSb ![y, x] F := fun x y hx hy => by
      have h := congr_arg (mSb ![x, y]) (fgl_comm W hW)
      rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair (by simp) (by simp))
        (mhs_pair hx hy)] at h
      have : (fun s => mSb ![x, y]
          (![mX (R := K) 1, mX 0] s)) = ![y, x] := by
        ext i; fin_cases i <;> simp [MvPowerSeries.subst_X (mhs_pair hx hy)]
      rw [this] at h; exact h.symm
    have hF_r0 : ∀ (x : MvPowerSeries (Fin 2) K), mCC x = 0 →
        mSb ![x, 0] F = x := fun x hx => by
      obtain ⟨he, hc1⟩ := fge_fadd W hW (fge_id W)
        (fge_zero W hW)
      have hid : mSb ![(pX : R), 0] F = pX :=
        fge_eq_cf1 W he (fge_id W)
          (by simpa using hc1)
      have hs : mSb (fun _ : Unit => x)
          (mSb ![(pX : R), 0] F) = x := by
        have h0 := congr_arg (pSb x) hid
        rwa [PowerSeries.subst_X (hasSubst_of_cc hx)] at h0
      rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hz0 (map_zero _))
          (PowerSeries.HasSubst.const (hasSubst_of_cc hx))] at hs
      refine (congr_fun (congr_arg mSb ?_) F).trans hs
      funext j; fin_cases j
      · exact (PowerSeries.subst_X (hasSubst_of_cc hx)).symm
      · exact (by rw [← MvPowerSeries.coe_substAlgHom (R := K)
            (PowerSeries.HasSubst.const (hasSubst_of_cc hx)), map_zero] :
            mSb (fun _ : Unit => x) (0 : R) = 0).symm
    have h4 : mSb ![u₀, u₁] F = mSb ![X₀, X₀] F := by
      have hu₀_eq : u₀ = mSb ![X₀, X₁] F := by
        have hXeq : (![X₀, X₁] : Fin 2 → MvPowerSeries (Fin 2) K) = mX := by
          funext j; fin_cases j <;> rfl
        symm; ext d; rw [coeff_mvSubst_pair_eq_sum hX₀ hX₁, Finset.sum_eq_single (d 0, d 1)]
        · have hdeq : fSg 0 (d 0) + fSg 1 (d 1) = d := by
            ext j; fin_cases j <;> simp
          have hmon : mCf d (X₀ ^ d 0 * X₁ ^ d 1) = 1 := by
            rw [MvPowerSeries.coeff_mul,
              Finset.sum_eq_single (fSg 0 (d 0), fSg 1 (d 1))]
            · simp [X₀, X₁, MvPowerSeries.coeff_X_pow]
            · intro q hq hne'
              simp only [X₀, X₁, MvPowerSeries.coeff_X_pow]
              split_ifs with g1 g2
              · exact absurd (Prod.ext g1 g2) hne'
              · exact mul_zero _
              · exact zero_mul _
              · exact zero_mul _
            · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hdeq) hn
          rw [hdeq, hmon, mul_one]
        · intro p _ hne'
          have hmon : mCf d (X₀ ^ p.1 * X₁ ^ p.2) = 0 := by
            rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun q hq => ?_
            have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            simp only [X₀, X₁, MvPowerSeries.coeff_X_pow]
            split_ifs with g1 g2
            · exfalso; apply hne'; rw [g1, g2] at hqs
              exact Prod.ext (by simpa using congr_arg (· 0) hqs)
                (by simpa using congr_arg (· 1) hqs)
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
          rw [hmon, mul_zero]
        · intro hn; exfalso; apply hn
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
            Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨by omega, by omega⟩
      dsimp only [u₁]; rw [hu₀_eq]
      rw [hassoc X₀ X₁ _ hX₀ hX₁ hu₁0,
        ← hassoc X₁ X₀ _ hX₁ hX₀ hi10, hcomm X₁ X₀ hX₁ hX₀,
        hassoc X₀ X₁ _ hX₀ hX₁ hi10, hF_inv, hF_r0 X₀ hX₀]
    have hd2_eq : d2 = mSb ![(pX : R), pX] F := by
      change mSb ![mSb ![0, pX] F,
        pX] F = _
      have hl0 : mSb ![(0 : R), pX] F = pX := by
        obtain ⟨he, hc1⟩ := fge_fadd W hW (fge_zero W hW)
          (fge_id W)
        exact fge_eq_cf1 W he (fge_id W)
          (by simpa using hc1)
      rw [hl0]
    rw [h4, hd2_eq]
    change _ = mSb (fun _ : Unit => X₀)
      (mSb ![(pX : R), pX] F)
    rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hz0 hz0)
      (PowerSeries.HasSubst.const (hasSubst_of_cc hX₀))]
    refine congr_fun (congr_arg mSb ?_) F
    funext j; fin_cases j <;> exact (PowerSeries.subst_X (hasSubst_of_cc hX₀)).symm

  have ha0 : ∀ _ : Unit, mCC X₀ = 0 := fun _ => hX₀
  have hinjX0 : Function.Injective
      (MvPowerSeries.substAlgHom (R := K) (MvPowerSeries.hasSubst_of_constantCoeff_zero ha0)) := by
    intro p q hpq
    ext n
    have hhs0 := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
    have hpq' : pSb X₀ p = pSb X₀ q :=
      (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhs0) p).symm.trans
        (hpq.trans (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhs0) q))
    have := congr_arg (mCf (fSg (0 : Fin 2) n)) hpq'
    rw [coeff_subst_eq_sum hX₀, coeff_subst_eq_sum hX₀] at this
    have hsing : ∀ s : R, ∑ k ∈ Finset.range
        (((fSg (0 : Fin 2) n : Fin 2 →₀ ℕ).sum fun _ m => m) + 1),
        pCf k s * mCf (fSg 0 n) (X₀ ^ k) =
        pCf n s := fun s => by
      rw [Finset.sum_eq_single n]
      · simp [X₀, MvPowerSeries.coeff_X_pow]
      · intro k _ hkn; rw [MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
        intro hk; exact hkn (by simpa using (congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hk).symm)
      · simp
    rwa [hsing p, hsing q] at this
  let emb0 := liftSubstAlgHom ha0 hinjX0
  have hpt_inj : Function.Injective
      (Point.map (R := K) (S := K) emb0 :
        (W.toAffine.baseChange _).Point → (W.toAffine.baseChange _).Point) := by
    intro P Q hPQ
    cases P <;> cases Q
    · rfl
    · change 0 = Point.map emb0 (Point.some _ _ _) at hPQ
      rw [Point.map_some] at hPQ; exact nomatch hPQ
    · change Point.map emb0 (Point.some _ _ _) = 0 at hPQ
      rw [Point.map_some] at hPQ; exact nomatch hPQ
    · simp only [Point.map_some,
        Point.some.injEq] at hPQ ⊢
      exact ⟨emb0.injective hPQ.1, emb0.injective hPQ.2⟩
  apply hpt_inj
  rw [map_add,
    (liftSubstAlgHom_formalPt W hW ha0 hinjX0 hz0 hz_ne : Point.map emb0 _ = _),
    (liftSubstAlgHom_formalPt W hW ha0 hinjX0 hd2_cc hd2_ne : Point.map emb0 _ = _)]
  have hXsub : mSb (fun _ : Unit => X₀) (pX : R) = X₀ :=
    PowerSeries.subst_X (hasSubst_of_cc hX₀)
  have hd2sub : mSb (fun _ : Unit => X₀) d2 =
      mSb ![u₀, u₁] (FGL W) := hFu.symm
  have hcalc : fPt W hW hX₀ hX₀_ne + fPt W hW hX₀ hX₀_ne =
      fPt W hW (cc_msub0 hu₀0 hu₁0 hu₀0) (by
        rw [hFu]; intro hk; apply hd2_ne; apply hinjX0
        rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hk) := by
    rw [← e_u, ← e_p, ← e_m, ← hneg1]; abel
  have hfe : ∀ {a b : MvPowerSeries (Fin 2) K} (ha : mCC a = 0) (ha' : a ≠ 0)
      (hb : mCC b = 0) (hb' : b ≠ 0), a = b → fPt W hW ha ha' = fPt W hW hb hb' := by
    rintro _ _ _ _ _ _ rfl; rfl
  exact (congr_arg₂ (· + ·) (hfe _ _ _ _ hXsub) (hfe _ _ _ _ hXsub)).trans
    (hcalc.trans (hfe _ _ _ _ hd2sub.symm))

private lemma subst_pair_inj_of_one {K : Type*} [Field K] {f : PowerSeries K}
    (hf0 : pCC f = 0) (hf_ne : f ≠ 0) :
    Function.Injective (MvPowerSeries.substAlgHom (R := K)
      (mhs_pair
        (cc_sub0
          (show mCC (mX 0 : MvPowerSeries (Fin 2) K) = 0 by simp) hf0)
        (cc_sub0
          (show mCC (mX 1 : MvPowerSeries (Fin 2) K) = 0 by simp) hf0))) := by
  have hfX0 : mCC
      (pSb (mX (0 : Fin 2) : MvPowerSeries (Fin 2) K) f) = 0 :=
    cc_sub0 (by simp) hf0
  have hfX1 : mCC
      (pSb (mX (1 : Fin 2) : MvPowerSeries (Fin 2) K) f) = 0 :=
    cc_sub0 (by simp) hf0
  intro g₁ g₂ hge
  by_contra hne
  have hsub0 : mSb
      ![pSb (mX 0) f, pSb (mX 1) f]
      (g₁ - g₂) = (0 : MvPowerSeries (Fin 2) K) := by
    rw [← MvPowerSeries.coe_substAlgHom (mhs_pair hfX0 hfX1), map_sub, hge, sub_self]
  obtain ⟨⟨m, uf⟩, huf, hffac⟩ := psFactor hf_ne
  dsimp only at huf hffac
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [this, pow_zero, one_mul] at hffac
    exact huf (by rw [← hffac]; exact hf0)
  have hex0 : ∃ r : ℕ, ∃ s : ℕ,
      mCf (fSg (0 : Fin 2) r + fSg 1 s) (g₁ - g₂) ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; apply sub_eq_zero.mp; ext d
    have hd : d = fSg 0 (d 0) + fSg 1 (d 1) := by ext i; fin_cases i <;> simp
    rw [map_zero, hd]; exact hall (d 0) (d 1)
  let r0 := Nat.find hex0
  let s0 := Nat.find (Nat.find_spec hex0)
  have hcr0s0 : mCf (fSg (0 : Fin 2) r0 + fSg 1 s0)
      (g₁ - g₂) ≠ 0 := Nat.find_spec (Nat.find_spec hex0)
  let e : Fin 2 →₀ ℕ := fSg 0 (m * r0) + fSg 1 (m * s0)
  have hpow_single : ∀ (i : Fin 2) (k t : ℕ),
      mCf (fSg i t)
        ((pSb (mX (R := K) i) f) ^ k) =
        pCf t (f ^ k) := by
    intro i k t
    rw [← subst_map_pow (by simp), coeff_subst_eq_sum (by simp), Finset.sum_eq_single t]
    · simp [MvPowerSeries.coeff_X_pow]
    · intro j _ hjt; rw [MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
      intro hk; exact hjt (by simpa using (congr_arg (fun d : Fin 2 →₀ ℕ => d i) hk).symm)
    · simp
  have hpow_other : ∀ (i : Fin 2) (k : ℕ) (d : Fin 2 →₀ ℕ), d (1 - i) ≠ 0 →
      mCf d ((pSb (mX (R := K) i) f) ^ k) = 0 := by
    intro i k d hdi
    rw [← subst_map_pow (by simp), coeff_subst_eq_sum (by simp)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
    intro hk; apply hdi; rw [hk]; fin_cases i <;> simp
  have hprod_coeff : ∀ p1 p2 : ℕ,
      mCf e ((pSb (mX 0) f) ^ p1 *
        (pSb (mX 1) f) ^ p2) =
      pCf (m * r0) (f ^ p1) * pCf (m * s0) (f ^ p2) := by
    intro p1 p2
    rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
      (fSg 0 (m * r0), fSg 1 (m * s0))]
    · rw [hpow_single 0 p1 (m * r0), hpow_single 1 p2 (m * s0)]
    · intro q hq hne'
      have hqs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      by_cases hq11 : q.1 1 = 0
      · by_cases hq20 : q.2 0 = 0
        · exfalso; apply hne'
          have e0 := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) hqs
          have e1 := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) hqs
          have h10 : q.1 0 = m * r0 := by simpa [e, hq20] using e0
          have h21 : q.2 1 = m * s0 := by simpa [e, hq11] using e1
          refine Prod.ext ?_ ?_
          · ext j; fin_cases j <;> simp [h10, hq11]
          · ext j; fin_cases j <;> simp [hq20, h21]
        · rw [hpow_other 1 p2 q.2 hq20, mul_zero]
      · rw [hpow_other 0 p1 q.1 hq11, zero_mul]
    · simp [memAD, e]
  have hfpow_lt : ∀ k t : ℕ, t < m * k → pCf t (f ^ k) = 0 := by
    intro k t hlt; rw [hffac, mul_pow, ← pow_mul]
    have : ∀ a (g : PowerSeries K) j, j < a → pCf j (pX ^ a * g) = 0 := by
      intro a; induction a with
      | zero => intro _ _ h; omega
      | succ a ih =>
        intro g j hj; rw [pow_succ', mul_assoc]
        cases j with
        | zero => simp
        | succ j' => rw [pCfSX]; exact ih g j' (by omega)
    exact this (m * k) (uf ^ k) t hlt
  have hfpow_eq : ∀ k : ℕ, pCf (m * k) (f ^ k) =
      pCC uf ^ k := by
    intro k; rw [hffac, mul_pow, ← pow_mul]
    have : ∀ a (g : PowerSeries K),
        pCf a (pX ^ a * g) = pCC g := by
      intro a; induction a with
      | zero => simp
      | succ a ih => intro g; rw [pow_succ', mul_assoc, pCfSX, ih]
    rw [this, map_pow]
  have h0e := congr_arg (mCf e) hsub0
  rw [map_zero, coeff_mvSubst_pair_eq_sum hfX0 hfX1, Finset.sum_eq_single (r0, s0)] at h0e
  · rw [hprod_coeff, hfpow_eq, hfpow_eq] at h0e
    exact mul_ne_zero hcr0s0 (mul_ne_zero (pow_ne_zero r0 huf) (pow_ne_zero s0 huf)) h0e
  · intro p _ hne'
    rw [hprod_coeff]
    rcases lt_trichotomy p.1 r0 with h1 | h1 | h1
    · rw [Classical.not_not.mp (fun hk => Nat.find_min hex0 h1 ⟨p.2, hk⟩), zero_mul]
    · rcases lt_trichotomy p.2 s0 with h2 | h2 | h2
      · rw [h1, Classical.not_not.mp (Nat.find_min (Nat.find_spec hex0) h2), zero_mul]
      · exact absurd (Prod.ext h1 h2) hne'
      · rw [hfpow_lt p.2 (m * s0) (by nlinarith), mul_zero, mul_zero]
    · rw [hfpow_lt p.1 (m * r0) (by nlinarith), zero_mul, mul_zero]
  · intro hn; exfalso; apply hn
    simp only [Finset.mem_product, Finset.mem_range]
    have : (e.sum fun _ k => k) = m * r0 + m * s0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; simp [e]
    rw [this]; constructor <;> nlinarith

private lemma subst_one_eq_zero {K : Type*} [Field K] {u f : PowerSeries K}
    (hu0 : pCC u = 0) (hu_ne : u ≠ 0)
    (hk : (pSb u f : PowerSeries K) = 0) : f = 0 :=
  subst_one_inj hu0 hu_ne (by rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hk)

private lemma not_integral_genPt_image {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (φ : EllipticEnd W)
    (hg : (W.toAffine.baseChange (FractionRing (PowerSeries K))).Nonsingular
      (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) pX /
        algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W))
      (-1 / algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W)))
    {x' y' : FractionRing (PowerSeries K)}
    (hns' : (W.toAffine.baseChange (FractionRing (PowerSeries K))).Nonsingular x' y')
    (hφg : φ.1 (FractionRing (PowerSeries K)) (Point.some _ _ hg) =
      Point.some x' y' hns')
    (sx sy : PowerSeries K)
    (hsx : algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) sx = x')
    (hsy : algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) sy = y') : False := by
  have hz0 : mCC (pX : PowerSeries K) = 0 :=
    pCCX
  have hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
  have hpt : fPt W hW hz0 hz_ne = Point.some _ _ hg := by
    have hXw : pSb (pX : PowerSeries K) (wW W) =
        wW W := ps_subst_X_self (wW W)
    simp only [fPt, hXw]
  let d2 : PowerSeries K := iFE W 2
  have hd2_cc : pCC d2 = 0 := (iFE_spec W hW 2).1.1
  have hd2_ne : d2 ≠ 0 := fun hk => (two_ne_zero (α := K)) <| by
    have hc : pCf 1 d2 = (2 : K) := by simpa using (iFE_spec W hW 2).2
    rw [hk, map_zero] at hc; exact hc.symm
  let c₀ : K := pCC sx
  let c₁ : K := pCC sy
  let σ₂ : FractionRing (PowerSeries K) →ₐ[K] FractionRing (PowerSeries K) :=
    liftSubstAlgHom (fun _ : Unit => hd2_cc) (subst_one_inj hd2_cc hd2_ne)
  have hσ_map : ∀ s : PowerSeries K,
      σ₂ (algebraMap (PowerSeries K) _ s) =
        algebraMap (PowerSeries K) _ (pSb d2 s) := fun s =>
    liftSubstAlgHom_coe (fun _ : Unit => hd2_cc) (subst_one_inj hd2_cc hd2_ne) s
  have hgen2 : Point.map (R := K) (S := K) σ₂ (Point.some _ _ hg) =
      Point.some _ _ hg + Point.some _ _ hg := by
    rw [← hpt, formalPt_dbl W hW]
    refine (liftSubstAlgHom_formalPt W hW (fun _ : Unit => hd2_cc)
      (subst_one_inj hd2_cc hd2_ne) hz0 hz_ne).trans ?_
    have hX2 : mSb (fun _ : Unit => d2) (pX : PowerSeries K) = d2 :=
      PowerSeries.subst_X (hasSubst_of_cc hd2_cc)
    dsimp only [fPt]; congr 2 <;> rw [hX2]
  have hnat0 : φ.1 _ (Point.some _ _ hg + Point.some _ _ hg) =
      Point.map (R := K) (S := K) σ₂ (φ.1 _ (Point.some _ _ hg)) :=
    hgen2 ▸ φ.2.1 _ _ σ₂ (Point.some _ _ hg)
  have hnat : Point.some x' y' hns' + Point.some x' y' hns' =
      Point.map (R := K) (S := K) σ₂ (Point.some x' y' hns') := by
    have hma : φ.1 _ (Point.some _ _ hg + Point.some _ _ hg) =
        φ.1 _ (Point.some _ _ hg) + φ.1 _ (Point.some _ _ hg) :=
      pt_map_add (φ.1 (FractionRing (PowerSeries K))) _ _
    exact (congr_arg₂ (· + ·) hφg.symm hφg.symm).trans
      (hma.symm.trans (hnat0.trans (congr_arg _ hφg)))
  rw [Point.map_some] at hnat
  have hC : ∀ a : K, algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
      (pC a) = algebraMap K _ a := fun _ => rfl
  have hcc_sub : ∀ s : PowerSeries K,
      pCC (pSb d2 s) = pCC s := fun s =>
    (PowerSeries.constantCoeff_subst (hasSubst_of_cc hd2_cc) s).trans
      ((finsum_eq_single _ 0 fun k hk => by
        rw [map_pow, show mCC d2 = 0 from hd2_cc, zero_pow hk, smul_zero]).trans
        (by simp))
  have hns0 : (W.toAffine.baseChange K).Nonsingular c₀ c₁ :=
    ns_of_eq W hW <| by
      rw [Affine.equation_iff]
      have he : y' ^ 2 + algebraMap K _ W.a₁ * x' * y' + algebraMap K _ W.a₃ * y' =
          x' ^ 3 + algebraMap K _ W.a₂ * x' ^ 2 + algebraMap K _ W.a₄ * x' +
          algebraMap K _ W.a₆ := (Affine.equation_iff x' y').mp hns'.left
      have hps : sy ^ 2 + pC W.a₁ * sx * sy + pC W.a₃ * sy =
          sx ^ 3 + pC W.a₂ * sx ^ 2 + pC W.a₄ * sx + pC W.a₆ :=
        frInj (PowerSeries K) (FractionRing (PowerSeries K))
          (by
            have h := he; rw [← hsx, ← hsy] at h
            simp only [← hC, ← map_pow, ← map_mul, ← map_add] at h
            exact h)
      have hcc := congr_arg pCC hps
      simp only [map_add, map_mul, map_pow, pCCC] at hcc
      exact hcc
  let d := 2 * sy + pC W.a₁ * sx + pC W.a₃
  let nm := 3 * sx ^ 2 + 2 * pC W.a₂ * sx + pC W.a₄ -
    pC W.a₁ * sy
  have hd_cc : pCC d = 2 * c₁ + W.a₁ * c₀ + W.a₃ := by
    simp only [d, c₀, c₁, map_add, map_mul, map_ofNat, pCCC]
  by_cases hsy_eq : y' = (W.toAffine.baseChange _).negY x' y'
  · rw [Point.add_of_Y_eq rfl hsy_eq] at hnat
    exact nomatch hnat
  · rw [Point.add_of_Y_ne hsy_eq,
      Point.some.injEq] at hnat
    have hd_val : y' - (W.toAffine.baseChange _).negY x' y' = algebraMap (PowerSeries K) _ d := by
      simp only [d, Affine.negY, map_add, map_mul, map_ofNat, hC, hsx, hsy]
      change y' - (-y' - algebraMap K _ W.a₁ * x' - algebraMap K _ W.a₃) = _; ring
    have hd_ne : algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) d ≠ 0 := by
      rw [← hd_val]; exact sub_ne_zero.mpr hsy_eq
    have hsl' : (W.toAffine.baseChange _).slope x' x' y' y' =
        algebraMap (PowerSeries K) _ nm / algebraMap (PowerSeries K) _ d := by
      rw [Affine.slope_of_Y_ne rfl hsy_eq, hd_val]; congr 1
      simp only [nm, map_sub, map_add, map_mul, map_pow, map_ofNat, hC, hsx, hsy]; rfl
    have hd1 := div_mul_cancel₀ (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) nm) hd_ne
    have hcl_x : nm ^ 2 + pC W.a₁ * nm * d -
        (pC W.a₂ + 2 * sx) * d ^ 2 = pSb d2 sx * d ^ 2 :=
      frInj (PowerSeries K) (FractionRing (PowerSeries K)) (by
        have hx_eq := hnat.1
        simp only [Affine.addX, hsl'] at hx_eq
        rw [← hsx, hσ_map] at hx_eq
        have hba1 : (W.toAffine.baseChange (FractionRing (PowerSeries K))).a₁ =
          algebraMap K _ W.a₁ := rfl
        have hba2 : (W.toAffine.baseChange (FractionRing (PowerSeries K))).a₂ =
          algebraMap K _ W.a₂ := rfl
        rw [hba1, hba2, ← hC W.a₁, ← hC W.a₂] at hx_eq
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
        linear_combination algebraMap _ _ d ^ 2 * hx_eq -
          (algebraMap _ _ nm + algebraMap _ _ nm / algebraMap _ _ d * algebraMap _ _ d +
            algebraMap _ _ (pC W.a₁) * algebraMap _ _ d) * hd1)
    by_cases hny : 2 * c₁ + W.a₁ * c₀ + W.a₃ = 0
    · have hcc_x := congr_arg pCC hcl_x
      have hnm_cc : pCC nm =
          3 * c₀ ^ 2 + 2 * W.a₂ * c₀ + W.a₄ - W.a₁ * c₁ := by
        simp only [nm, c₀, c₁, map_sub, map_add, map_mul, map_pow, map_ofNat,
          pCCC]
      simp only [map_sub, map_add, map_mul, map_pow, hd_cc, hnm_cc, hny] at hcc_x
      have hnm0 : 3 * c₀ ^ 2 + 2 * W.a₂ * c₀ + W.a₄ - W.a₁ * c₁ = 0 :=
        eq_zero_of_mul_self_eq_zero (by linear_combination hcc_x)
      exact hns0.2.elim
        (fun h1 => h1 (by simp [Affine.polynomialX, Polynomial.evalEval]; linear_combination -hnm0))
        (fun h2 => h2 (by simp [Affine.polynomialY, Polynomial.evalEval]; linear_combination hny))
    · have hcl_y : -(nm * (pSb d2 sx - sx) + sy * d) -
          pC W.a₁ * pSb d2 sx * d - pC W.a₃ * d =
          pSb d2 sy * d :=
      frInj (PowerSeries K) (FractionRing (PowerSeries K)) (by
          have hy_eq := hnat.2
          simp only [Affine.addY, Affine.negAddY, Affine.negY] at hy_eq
          rw [hnat.1, hsl', show (W.toAffine.baseChange (FractionRing (PowerSeries K))).a₁ =
              algebraMap K _ W.a₁ from rfl,
            show (W.toAffine.baseChange (FractionRing (PowerSeries K))).a₃ =
              algebraMap K _ W.a₃ from rfl,
            ← hC W.a₁, ← hC W.a₃, ← hsx, ← hsy, hσ_map sx, hσ_map sy] at hy_eq
          simp only [map_sub, map_neg, map_add, map_mul]
          linear_combination algebraMap _ _ d * hy_eq +
            (algebraMap _ _ (pSb d2 sx) - algebraMap _ _ sx) * hd1)
      have hcy := congr_arg pCC hcl_y
      simp only [map_sub, map_neg, map_add, map_mul, pCCC,
        hcc_sub, hd_cc, sub_self, mul_zero, zero_add] at hcy
      change -(c₁ * _) - W.a₁ * c₀ * _ - W.a₃ * _ = c₁ * _ at hcy
      exact hny (mul_right_cancel₀ hny (by linear_combination -hcy))

private theorem ex_ifs {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (φ : EllipticEnd W) :
    ∃ f : PowerSeries K, IsInducedFormalSeries W φ f := by
  rcases φ.2.2 with hzero | ⟨p₁, q₁, p₂, q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁₀, hq₂₀⟩, hrat⟩
  · exact ⟨0, fge_zero W hW, Or.inl ⟨hzero, rfl⟩⟩
  · let _ : Field L₀ := fL₀
    let _ : Algebra K L₀ := aL₀
    let R := PowerSeries K
    let L := FractionRing R
    let ι := algebraMap R L
    have hz0 : pCC (pX : R) = 0 := by simp
    have hz_ne : (pX : R) ≠ 0 := PowerSeries.X_ne_zero
    have hw_self : (pSb (pX : R) (wW W) : R) =
        wW W := PowerSeries.X_subst _
    have hgen_ns : (W.toAffine.baseChange L).Nonsingular
        (ι pX / ι (wW W)) (-1 / ι (wW W)) := by
      have h1 := formalPt_equation W hz0 hz_ne
      rw [hw_self] at h1
      exact ns_of_eq W hW h1
    have hq₁ : mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
        (mpM (algebraMap K L) q₁) ≠ 0 :=
      eval_genPt_ne_zero W hns₀.left hq₁₀
    have hq₂ : mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
        (mpM (algebraMap K L) q₂) ≠ 0 :=
      eval_genPt_ne_zero W hns₀.left hq₂₀
    obtain ⟨hns', hφgen⟩ := hrat L _ _ hgen_ns hq₁ hq₂
    set x' := mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
      (mpM (algebraMap K L) p₁) /
      mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
      (mpM (algebraMap K L) q₁)
    set y' := mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
      (mpM (algebraMap K L) p₂) /
      mpE ![ι pX / ι (wW W), -1 / ι (wW W)]
      (mpM (algebraMap K L) q₂)
    have hpt_eq : fPt W hW hz0 hz_ne =
        Point.some _ _ hgen_ns := by
      simp only [fPt, Point.some.injEq, hw_self]; exact ⟨rfl, rfl⟩
    let d2 : R := iFE W 2
    have hd2_spec := iFE_spec W hW 2
    have hd2_cc : pCC d2 = 0 := hd2_spec.1.1
    have hd2_ne : d2 ≠ 0 := fun hk => (two_ne_zero (α := K)) <| by
      have hc : pCf 1 d2 = (2 : K) := by simpa using hd2_spec.2
      rw [hk, map_zero] at hc; exact hc.symm
    have hdbl_gen : fPt W hW hz0 hz_ne + fPt W hW hz0 hz_ne =
        fPt W hW hd2_cc hd2_ne := formalPt_dbl W hW
    rcases w_ord_dich W hns'.left with ⟨sx, sy, hsx, hsy⟩ |
      ⟨f, hf0, hf_ne, hy', hf_eq, hx'_eq, hy'_eq⟩
    · exact False.elim (not_integral_genPt_image W hW φ hgen_ns hns' hφgen sx sy hsx hsy)
    ·
      have hφ_fpt : φ.1 L (fPt W hW hz0 hz_ne) = fPt W hW hf0 hf_ne := by
        rw [hpt_eq, hφgen]; simp only [fPt, Point.some.injEq]
        exact ⟨hx'_eq, hy'_eq⟩

      have hf_end : IsFormalGroupEnd (FGL W) f := by
        refine ⟨hf0, ?_⟩
        let M := MvPowerSeries (Fin 2) K
        let LM := FractionRing M
        have hmap : ∀ (u : M) (hu0 : mCC u = 0) (hu : u ≠ 0),
            let fu := pSb u f
            ∃ (hfu0 : mCC fu = 0) (hfu : fu ≠ 0),
              φ.1 LM (fPt W hW hu0 hu) = fPt W hW hfu0 hfu := by
          intro u hu0 hu
          have hau : ∀ _ : Unit, mCC u = 0 := fun _ => hu0
          have hinju : Function.Injective
              (MvPowerSeries.substAlgHom (R := K) (MvPowerSeries.hasSubst_of_constantCoeff_zero hau)) := by
            intro a b hab
            by_contra hne
            obtain ⟨⟨m, v⟩, hv, hfac⟩ := psFactor (sub_ne_zero.mpr hne)
            have hhsu := MvPowerSeries.hasSubst_of_constantCoeff_zero hau
            have hab' : pSb u a = pSb u b :=
              (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhsu) a).symm.trans
                (hab.trans (congr_fun (MvPowerSeries.coe_substAlgHom (R := K) hhsu) b))
            have hd : pSb u (a - b) = 0 := by
              rw [subst_map_sub hu0]; exact sub_eq_zero.mpr hab'
            rw [hfac, subst_map_mul hu0, subst_map_pow hu0,
              PowerSeries.subst_X (hasSubst_of_cc hu0)] at hd
            rcases mul_eq_zero.mp hd with h1 | h2
            · exact pow_ne_zero m hu h1
            · have hcv : mCC (pSb u v) =
                  pCC v := by
                rw [← mCf0, coeff_subst_eq_sum hu0]
                simp [pCf0]
              rw [h2, map_zero] at hcv; exact hv hcv.symm
          let τ : L →ₐ[K] LM := liftSubstAlgHom hau hinju
          have hnat := φ.2.1 L LM τ (fPt W hW hz0 hz_ne)
          have hXu : mSb (fun _ : Unit => u) (pX : R) = u :=
            PowerSeries.subst_X (hasSubst_of_cc hu0)
          have h1 : Point.map (R := K) (S := K) τ (fPt W hW hz0 hz_ne) =
              fPt W hW hu0 hu :=
            (liftSubstAlgHom_formalPt W hW hau hinju hz0 hz_ne).trans
              (by simp only [fPt, hXu])
          have hfu0 : mCC (pSb u f) = 0 :=
            cc_sub0 hu0 hf0
          have hfu_ne : (pSb u f : M) ≠ 0 := fun hk =>
            hf_ne (hinju (by rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hk))
          have h2 : Point.map (R := K) (S := K) τ (fPt W hW hf0 hf_ne) =
              fPt W hW hfu0 hfu_ne :=
            (liftSubstAlgHom_formalPt W hW hau hinju hf0 hf_ne).trans rfl
          exact ⟨hfu0, hfu_ne, (congr_arg (φ.1 LM) h1.symm).trans
            (hnat.trans ((congr_arg _ hφ_fpt).trans h2))⟩
        have hX0 : mCC (mX (R := K) (0 : Fin 2)) = 0 := by simp
        have hX1 : mCC (mX (R := K) (1 : Fin 2)) = 0 := by simp
        have hX0_ne : (mX (0 : Fin 2) : M) ≠ 0 := fun hc => (one_ne_zero (α := K))
          (by simpa [MvPowerSeries.coeff_X] using
            (congr_arg (mCf (fSg (0 : Fin 2) 1)) hc).symm)
        have hX1_ne : (mX (1 : Fin 2) : M) ≠ 0 := fun hc => (one_ne_zero (α := K))
          (by simpa [MvPowerSeries.coeff_X] using
            (congr_arg (mCf (fSg (1 : Fin 2) 1)) hc).symm)
        have hF0 := cc_fgl W
        have hF_ne : FGL W ≠ 0 := fun hc => (one_ne_zero (α := K))
          (by simpa [hc] using (cf_sg_fgl W 0).symm)
        obtain ⟨hfX0, _, p0⟩ := hmap _ hX0 hX0_ne
        obtain ⟨hfX1, _, p1⟩ := hmap _ hX1 hX1_ne
        obtain ⟨_, _, pF⟩ := hmap _ hF0 hF_ne
        have hinj_pair := subst_pair_inj_of_one hf0 hf_ne
        have hadd := formalPt_add_of_indep W hW hfX0 hfX1 hinj_pair
        have hp : φ.1 LM (fPt W hW hX0 hX0_ne) + φ.1 LM (fPt W hW hX1 hX1_ne) =
            φ.1 LM (fPt W hW (cc_fgl W) hF_ne) :=
          (pt_map_add (φ.1 LM) (fPt W hW hX0 hX0_ne) (fPt W hW hX1 hX1_ne)).symm.trans
            (congr_arg (φ.1 LM) (formalPt_add_pair W hW))
        rw [p0, p1, pF] at hp
        exact formalPt_eq_of_x_div_y W hW _ _ _ _ (hp.symm.trans hadd)
      exact ⟨f, hf_end, Or.inr ⟨hgen_ns, x', y', hns', hφgen, hy', hf_eq⟩⟩

private lemma inducedFormalSeries_unique {K : Type} [Field K] (W : WeierstrassCurve K)
    {φ : EllipticEnd W} {f₁ f₂ : PowerSeries K}
    (h₁ : IsInducedFormalSeries W φ f₁) (h₂ : IsInducedFormalSeries W φ f₂) :
    f₁ = f₂ := by
  rcases h₁.2 with ⟨hz1, rfl⟩ | ⟨hg1, x1, y1, hn1, he1, _, hf1⟩ <;>
  rcases h₂.2 with ⟨hz2, rfl⟩ | ⟨hg2, x2, y2, hn2, he2, _, hf2⟩
  · rfl
  · rw [hz1] at he2; nomatch he2
  · rw [hz2] at he1; nomatch he1
  · have hxy := Point.some.inj (he1.symm.trans he2)
    exact frInj (PowerSeries K) _ (hf1.trans (by rw [hxy.1, hxy.2, ← hf2]))

private lemma ifs_eq0 {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {φ : EllipticEnd W} (h : IsInducedFormalSeries W φ 0) :
    ∀ (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point), φ.1 L P = 0 := by
  rcases h.2 with ⟨hz, _⟩ | ⟨hg, x', y', hns', heq, hy', hf0⟩
  · exact hz
  · exfalso
    have hf0' : -x' / y' = 0 := by rw [← hf0, map_zero]
    have hx0 : x' = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hf0').resolve_right hy')
    subst hx0

    have hy_const : ∃ c : K, y' = algebraMap K _ c := by
      have he := (Affine.equation_iff 0 y').mp hns'.left
      change y' ^ 2 + _ * 0 * y' + algebraMap K _ W.a₃ * y' =
        0 ^ 3 + _ * 0 ^ 2 + _ * 0 + algebraMap K _ W.a₆ at he
      have hquad : y' ^ 2 + algebraMap K _ W.a₃ * y' - algebraMap K _ W.a₆ = 0 := by
        linear_combination he
      have hy_ge : ∀ hy : y' ≠ 0, 0 ≤ frOrd hy := fun hy => by
        by_contra hlt
        have hy2o : frOrd (pow_ne_zero 2 hy) = 2 * frOrd hy := frOrd_pow hy 2
        let rest := algebraMap K _ W.a₃ * y' - algebraMap K _ W.a₆
        have hrest : ∀ hr : rest ≠ 0, frOrd hy ≤ frOrd hr := fun hr => by
          let rest' := algebraMap K (FractionRing (PowerSeries K)) W.a₃ * y' +
            algebraMap K (FractionRing (PowerSeries K)) (-W.a₆)
          have hrr : rest = rest' := by simp [rest, rest', sub_eq_add_neg]
          have hr' : rest' ≠ 0 := hrr ▸ hr
          obtain ⟨u, hu, eu⟩ := (frFactor hr').choose_spec
          rw [frOrd_unique hr hu (hrr.trans eu)]
          refine frOrd_add_ge (fun h1 => ?_) (fun h2 => ?_) hr'
          · have hc := left_ne_zero_of_mul h1
            have hco : frOrd hc = 0 := frOrd_unique hc (k := 0) (u := pC W.a₃)
              (by intro hk; rw [pCCC] at hk; exact hc (by rw [hk, map_zero])) (by simp; rfl)
            rw [frOrd_mul hc hy, hco]; omega
          · have hco : frOrd h2 = 0 := frOrd_unique h2 (k := 0) (u := pC (-W.a₆))
              (by intro hk; rw [pCCC] at hk; exact h2 (by rw [hk, map_zero])) (by simp; rfl)
            omega
        have hne : y' ^ 2 + rest ≠ 0 := by
          by_cases hr0 : rest = 0
          · rw [hr0, add_zero]; exact pow_ne_zero 2 hy
          · exact (frOrd_add_of_lt (pow_ne_zero 2 hy) hr0 (by have := hrest hr0; omega)).1
        exact hne (by simp only [rest]; linear_combination hquad)
      obtain ⟨sy, hsy, _⟩ := exists_ps_of_frOrd_nonneg hy_ge
      let c := pCC sy
      refine ⟨c, ?_⟩
      rw [← hsy]
      change algebraMap (PowerSeries K) _ sy = algebraMap (PowerSeries K) _ (pC c)
      refine congr_arg _ ?_
      by_contra hne
      have hsub : sy - pC c ≠ 0 := sub_ne_zero.mpr hne
      have hps : sy ^ 2 + pC W.a₃ * sy - pC W.a₆ = 0 :=
        frInj (PowerSeries K) (FractionRing (PowerSeries K)) (by
          have hC : ∀ a : K, algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
              (pC a) = algebraMap K _ a := fun _ => rfl
          rw [map_zero, map_sub, map_add, map_pow, map_mul, hC, hC, hsy]; exact hquad)
      have hc0 : c ^ 2 + W.a₃ * c - W.a₆ = 0 := by
        simpa [c, sq] using congr_arg pCC hps
      have hfac : (sy - pC c) * (sy + pC (c + W.a₃)) = 0 := by
        have : pC (c ^ 2 + W.a₃ * c - W.a₆) = (0 : PowerSeries K) := by rw [hc0, map_zero]
        simp only [map_sub, map_add, map_pow, map_mul] at this ⊢
        linear_combination hps - this
      have h2eq : sy = -pC (c + W.a₃) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hsub)
      have hc_eq : c = -(c + W.a₃) := by simpa [c] using congr_arg pCC h2eq
      exact hne (by rw [h2eq, ← map_neg, ← hc_eq])
    obtain ⟨c, rfl⟩ := hy_const
    let d2 : PowerSeries K := iFE W 2
    have hd2_cc : pCC d2 = 0 := (iFE_spec W hW 2).1.1
    have hd2_ne : d2 ≠ 0 := fun hk => (two_ne_zero (α := K)) <| by
      have hc : pCf 1 d2 = (2 : K) := by simpa using (iFE_spec W hW 2).2
      rw [hk, map_zero] at hc; exact hc.symm
    have ha2 : ∀ _ : Unit, pCC d2 = 0 := fun _ => hd2_cc
    have hinj2 := subst_one_inj hd2_cc hd2_ne
    let σ₂ := liftSubstAlgHom ha2 hinj2
    have hz0 : pCC (pX : PowerSeries K) = 0 := by simp
    have hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
    have hpt_eq : fPt W hW hz0 hz_ne = Point.some _ _ hg := by
      simp only [fPt, ps_subst_X_self]
    have hgen2 : Point.map (R := K) (S := K) σ₂
        (Point.some _ _ hg) =
        Point.some _ _ hg +
          Point.some _ _ hg := by
      rw [← hpt_eq, formalPt_dbl W hW]
      refine (liftSubstAlgHom_formalPt W hW ha2 hinj2 hz0 hz_ne).trans ?_
      have hX2 : mSb (fun _ : Unit => d2) (pX : PowerSeries K) = d2 :=
        PowerSeries.subst_X (hasSubst_of_cc hd2_cc)
      dsimp only [fPt]; congr 2 <;> rw [hX2]
    have hnat : φ.1 (FractionRing (PowerSeries K))
          (Point.some _ _ hg +
            Point.some _ _ hg) =
        Point.map (R := K) (S := K) σ₂
          (φ.1 (FractionRing (PowerSeries K)) (Point.some _ _ hg)) :=
      hgen2 ▸ φ.2.1 (FractionRing (PowerSeries K)) (FractionRing (PowerSeries K)) σ₂
        (Point.some _ _ hg)
    have hfix0 : Point.some 0 (algebraMap K _ c) hns' +
        Point.some 0 (algebraMap K _ c) hns' =
        Point.map (R := K) (S := K) σ₂ (Point.some 0 (algebraMap K _ c) hns') :=
      (congr_arg₂ (· + ·) heq.symm heq.symm).trans
        ((pt_map_add (φ.1 (FractionRing (PowerSeries K))) _ _).symm.trans
          (hnat.trans (congr_arg _ heq)))
    clear hnat; rename' hfix0 => hnat
    rw [Point.map_some] at hnat
    have hfix' : Point.some 0 (algebraMap K _ c) hns' +
        Point.some 0 (algebraMap K _ c) hns' =
        Point.some 0 (algebraMap K _ c) hns' := by
      refine hnat.trans ?_
      have h0e : σ₂ 0 = (0 : FractionRing (PowerSeries K)) := map_zero σ₂
      have hce : σ₂ (algebraMap K _ c) = algebraMap K (FractionRing (PowerSeries K)) c :=
        σ₂.commutes c
      change Point.some (σ₂ 0) (σ₂ (algebraMap K _ c)) _ = _
      simp only [h0e, hce]
    exact nomatch (add_left_cancel (hfix'.trans (add_zero _).symm))

private lemma genPt_ns {K : Type*} [Field K] (W : WeierstrassCurve K) (hW : W.IsElliptic) :
    (W.toAffine.baseChange (FractionRing (PowerSeries K))).Nonsingular
      (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) pX /
        algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W))
      (-1 / algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W)) := by
  have hXw : pSb (pX : PowerSeries K) (wW W) =
      wW W := ps_subst_X_self (wW W)
  have h := ns_of_eq W hW
    (formalPt_equation W (u := (pX : PowerSeries K))
      pCCX PowerSeries.X_ne_zero)
  rwa [hXw] at h

private noncomputable def eSl {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (φ : EllipticEnd W) : K :=
  pCf 1 (ex_ifs W hW φ).choose

private lemma esl_of_ind {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {φ : EllipticEnd W} {f : PowerSeries K}
    (hf : IsInducedFormalSeries W φ f) :
    eSl W hW φ = pCf 1 f :=
  congr_arg (pCf 1)
    (inducedFormalSeries_unique W (ex_ifs W hW φ).choose_spec hf)

private lemma ifs_fpt {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {φ : EllipticEnd W} {f : PowerSeries K}
    (hf : IsInducedFormalSeries W φ f) (hf_ne : f ≠ 0) :
    have hz0 : mCC (pX : PowerSeries K) = 0 := pCCX
    have hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
    φ.1 (FractionRing (PowerSeries K)) (fPt W hW hz0 hz_ne) =
      fPt W hW hf.1.1 hf_ne := by
  intro hz0 hz_ne
  rcases hf.2 with ⟨_, rfl⟩ | ⟨hg, x', y', hns', hφg, hy', hf_eq⟩
  · exact absurd rfl hf_ne
  · have hpt : fPt W hW hz0 hz_ne = Point.some _ _ hg := by
      have hXw : pSb (pX : PowerSeries K) (wW W) =
          wW W := ps_subst_X_self (wW W)
      simp only [fPt, hXw]
    rw [hpt, hφg]
    rcases w_ord_dich W hns'.left with ⟨sx, sy, hsx, hsy⟩ |
      ⟨g, hg0, hg_ne, _, hg_eq, hx', hy'⟩
    · exact False.elim (not_integral_genPt_image W hW φ hg hns' hφg sx sy hsx hsy)
    · have hfg : f = g := frInj (PowerSeries K) _ (hf_eq.trans hg_eq.symm)
      subst hfg
      simp only [fPt, Point.some.injEq]
      exact ⟨hx', hy'⟩

private lemma inducedFormalSeries_formalPt_subst {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) {φ : EllipticEnd W} {f : PowerSeries K}
    (hf : IsInducedFormalSeries W φ f) (hf_ne : f ≠ 0)
    {u : PowerSeries K} (hu0 : pCC u = 0) (hu_ne : u ≠ 0) :
    have hfu0 : mCC (pSb u f : PowerSeries K) = 0 :=
      cc_sub0 hu0 hf.1.1
    have hfu_ne : (pSb u f : PowerSeries K) ≠ 0 :=
      fun hk => hf_ne (subst_one_eq_zero hu0 hu_ne hk)
    φ.1 (FractionRing (PowerSeries K)) (fPt W hW hu0 hu_ne) =
      fPt W hW hfu0 hfu_ne := by
  intro hfu0 hfu_ne
  have hz0 : mCC (pX : PowerSeries K) = 0 := pCCX
  have hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
  have hau : ∀ _ : Unit, pCC u = 0 := fun _ => hu0
  have hinju := subst_one_inj hu0 hu_ne
  let τ : FractionRing (PowerSeries K) →ₐ[K] FractionRing (PowerSeries K) :=
    liftSubstAlgHom hau hinju
  have hnat := φ.2.1 _ _ τ (fPt W hW hz0 hz_ne)
  have hXu : mSb (fun _ : Unit => u) (pX : PowerSeries K) = u :=
    PowerSeries.subst_X (hasSubst_of_cc hu0)
  have h1 : Point.map (R := K) (S := K) τ (fPt W hW hz0 hz_ne) =
      fPt W hW hu0 hu_ne :=
    (liftSubstAlgHom_formalPt W hW hau hinju hz0 hz_ne).trans
      (by simp only [fPt, hXu])
  have h2 : Point.map (R := K) (S := K) τ (fPt W hW hf.1.1 hf_ne) =
      fPt W hW hfu0 hfu_ne :=
    (liftSubstAlgHom_formalPt W hW hau hinju hf.1.1 hf_ne).trans
      (by dsimp only [fPt]; rfl)
  exact (congr_arg (φ.1 _) h1.symm).trans (hnat.trans ((congr_arg _ (ifs_fpt W hW hf hf_ne)).trans h2))

private lemma formalPt_add_ps_chord_fin {K : Type} [Field K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {f₁ f₂ z₃ : PowerSeries K} (h₁ : pCC f₁ = 0) (hf₁ : f₁ ≠ 0)
    (h₂ : pCC f₂ = 0) (hf₂ : f₂ ≠ 0) (hz₃0 : pCC z₃ = 0) (hz₃_ne : z₃ ≠ 0)
    {lam nu den : PowerSeries K}
    (hf₃_z3 : mSb ![f₁, f₂] (FGL W) = pSb z₃ (fInv W))
    (hw₁_lin : pSb f₁ (wW W) = lam * f₁ + nu)
    (hw₂_lin : pSb f₂ (wW W) = lam * f₂ + nu)
    (hw₃_eq : lam * z₃ + nu = pSb z₃ (wW W))
    (hnu_ne : algebraMap _ (FractionRing (PowerSeries K)) nu ≠ 0)
    (h1den_ne : algebraMap _ (FractionRing (PowerSeries K)) (1 + den) ≠ 0)
    (hx_ne : algebraMap _ (FractionRing (PowerSeries K)) f₁ /
        algebraMap _ (FractionRing (PowerSeries K)) (pSb f₁ (wW W)) ≠
      algebraMap _ (FractionRing (PowerSeries K)) f₂ /
        algebraMap _ (FractionRing (PowerSeries K)) (pSb f₂ (wW W)))
    (hv1 : (1 + den) * (pSb f₁ (wW W) * pSb f₂ (wW W) * (lam * z₃ + nu)) = nu ^ 3)
    (hv2 : (1 + den) * (f₁ * pSb f₂ (wW W) * (lam * z₃ + nu) +
        f₂ * pSb f₁ (wW W) * (lam * z₃ + nu) + z₃ * pSb f₁ (wW W) * pSb f₂ (wW W)) =
      nu * (lam ^ 2 + pC W.a₁ * lam * nu - pC W.a₂ * nu ^ 2)) :
    fPt W hW h₁ hf₁ + fPt W hW h₂ hf₂ =
      if hf₃ : mSb ![f₁, f₂] (FGL W) = 0 then 0
      else fPt W hW (cc_msub0 h₁ h₂ (cc_fgl W)) hf₃ := by
  let R := PowerSeries K
  let L := FractionRing R
  let ι := algebraMap R L
  let w₁ : R := pSb f₁ (wW W)
  let w₂ : R := pSb f₂ (wW W)
  let w₃ : R := lam * z₃ + nu
  have hw₁_ne : ι w₁ ≠ 0 := mt (fun h => frInj R L (h.trans (map_zero _).symm)) (sub_wW_ne0 h₁ hf₁ W)
  have hw₂_ne : ι w₂ ≠ 0 := mt (fun h => frInj R L (h.trans (map_zero _).symm)) (sub_wW_ne0 h₂ hf₂ W)
  have hw₃_ne : ι w₃ ≠ 0 := by
    change ι (lam * z₃ + nu) ≠ 0; rw [hw₃_eq]
    exact mt (fun h => frInj R L (h.trans (map_zero _).symm)) (sub_wW_ne0 hz₃0 hz₃_ne W)
  obtain ⟨hF0', hF', hneg3⟩ := formalPt_neg W hW (show mCC z₃ = 0 from hz₃0) hz₃_ne
  have hf₃_ne : mSb ![f₁, f₂] (FGL W) ≠ 0 := by rwa [hf₃_z3]
  rw [dif_neg hf₃_ne]
  have el1 : ι w₁ = ι lam * ι f₁ + ι nu := by dsimp only [w₁]; rw [hw₁_lin, map_add, map_mul]
  have el2 : ι w₂ = ι lam * ι f₂ + ι nu := by dsimp only [w₂]; rw [hw₂_lin, map_add, map_mul]
  have el3 : ι w₃ = ι lam * ι z₃ + ι nu := by dsimp only [w₃]; rw [map_add, map_mul]
  have ev1 : ι (1 + den) * (ι w₁ * ι w₂ * ι w₃) = ι nu ^ 3 := by
    simpa only [w₁, w₂, w₃, map_mul, map_pow] using congr_arg ι hv1
  have ev2 : ι (1 + den) * (ι f₁ / ι w₁ * ι w₁ * ι w₂ * ι w₃ +
      ι f₂ / ι w₂ * ι w₂ * ι w₁ * ι w₃ + ι z₃ / ι w₃ * ι w₃ * ι w₁ * ι w₂) =
      ι nu * (ι lam ^ 2 + algebraMap K L W.a₁ * ι lam * ι nu - algebraMap K L W.a₂ * ι nu ^ 2) := by
    have hC : ∀ c : K, ι (pC c) = algebraMap K L c := fun _ => rfl
    rw [div_mul_cancel₀ _ hw₁_ne, div_mul_cancel₀ _ hw₂_ne, div_mul_cancel₀ _ hw₃_ne]
    simpa only [w₁, w₂, w₃, map_mul, map_add, map_sub, map_pow, hC] using congr_arg ι hv2
  have hslope := formalPt_slope_eq (dec := inferInstance) W (ι f₁) (ι f₂) (ι w₁) (ι w₂) (ι lam) (ι nu)
    hw₁_ne hw₂_ne hnu_ne hx_ne el1 el2
  obtain ⟨haddX, hnegAddY⟩ := formalPt_add_finish W
    (ι f₁ / ι w₁) (ι f₂ / ι w₂) (ι z₃ / ι w₃) (-1 / ι w₁) (-1 / ι w₃)
    (ι lam) (ι nu) (ι w₁) (ι w₂) (ι w₃) (ι (1 + den))
    hw₁_ne hw₂_ne hw₃_ne hnu_ne h1den_ne rfl rfl
    (by rwa [div_mul_cancel₀ _ hw₁_ne]) (by rwa [div_mul_cancel₀ _ hw₃_ne]) ev1 ev2
  have he3 : fPt W hW (cc_msub0 h₁ h₂ (cc_fgl W)) hf₃_ne = fPt W hW hF0' hF' := by
    simp only [fPt, hf₃_z3]
  rw [he3, ← hneg3]; dsimp only [fPt]
  rw [Point.add_of_X_ne hx_ne, Point.neg_some, Point.some.injEq, hslope]
  exact ⟨by dsimp only [w₃] at haddX; rwa [← hw₃_eq],
    by dsimp only [Affine.addY]; dsimp only [w₃] at haddX hnegAddY; rw [hnegAddY, haddX, ← hw₃_eq]⟩

private lemma formalPt_add_ps_chord {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) {f₁ f₂ : PowerSeries K}
    (h₁ : pCC f₁ = 0) (hf₁ : f₁ ≠ 0)
    (h₂ : pCC f₂ = 0) (hf₂ : f₂ ≠ 0)
    (heq : f₂ ≠ f₁) (hinv : f₂ ≠ pSb f₁ (fInv W)) :
    let f₃ : PowerSeries K := mSb ![f₁, f₂] (FGL W)
    fPt W hW h₁ hf₁ + fPt W hW h₂ hf₂ =
      if hf₃ : f₃ = 0 then 0
      else fPt W hW
        (cc_msub0 h₁ h₂ (cc_fgl W)) hf₃ := by
  intro f₃
  let R := PowerSeries K
  let L := FractionRing R
  let ι := algebraMap R L
  have hinj := frInj R L
  have hhs := mhs_pair h₁ h₂
  let σ := MvPowerSeries.substAlgHom (R := K) hhs
  have hσX0 : σ (mX 0) = f₁ := MvPowerSeries.substAlgHom_X hhs 0
  have hσX1 : σ (mX 1) = f₂ := MvPowerSeries.substAlgHom_X hhs 1
  have hσC : ∀ c : K, σ (mC c) = pC c := fun c => σ.commutes c
  let w₁ : R := pSb f₁ (wW W)
  let w₂ : R := pSb f₂ (wW W)
  let lam : R := mSb ![f₁, f₂] (fLam W)
  have hσ_lam : σ (fLam W) = lam := congr_fun (MvPowerSeries.coe_substAlgHom hhs) _
  let nu : R := w₁ - lam * f₁
  have hlam0 : mCC lam = 0 :=
    cc_msub0 h₁ h₂ (cc_fLam W)
  have hsw : ∀ (i : Fin 2), σ (pSb (mX i) (wW W)) =
      pSb (![f₁, f₂] i) (wW W) := fun i => by
    have hxi : mCC (mX (R := K) i) = 0 := by simp
    rw [show σ (pSb (mX i) (wW W)) =
      mSb ![f₁, f₂] (pSb (mX i) (wW W))
      from congr_fun (MvPowerSeries.coe_substAlgHom hhs) _]
    exact (MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc hxi)) hhs (wW W)).trans
      (congr_arg (fun v : R => pSb v (wW W))
        (MvPowerSeries.subst_X hhs i))
  have hlam_sub : lam * (f₂ - f₁) = w₂ - w₁ := by
    have h := congr_arg σ (formalLambda_mul_sub W)
    simpa only [map_mul, map_sub, hσ_lam, hsw 0, hsw 1, hσX0, hσX1,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hw₁_lin : w₁ = lam * f₁ + nu := by simp [nu]
  have hw₂_lin : w₂ = lam * f₂ + nu := by simp only [nu]; linear_combination -hlam_sub
  have hw₁_ne : ι w₁ ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 h₁ hf₁ W)
  have hw₂_ne : ι w₂ ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) (sub_wW_ne0 h₂ hf₂ W)
  have hx_ne : ι f₁ / ι w₁ ≠ ι f₂ / ι w₂ := fun hxe => by
    have he1 : (-1 / ι w₁) ^ 2 + algebraMap K L W.a₁ * (ι f₁ / ι w₁) * (-1 / ι w₁) +
        algebraMap K L W.a₃ * (-1 / ι w₁) =
        (ι f₁ / ι w₁) ^ 3 + algebraMap K L W.a₂ * (ι f₁ / ι w₁) ^ 2 +
        algebraMap K L W.a₄ * (ι f₁ / ι w₁) + algebraMap K L W.a₆ :=
      (Affine.equation_iff _ _).mp (formalPt_equation W h₁ hf₁)
    have he2 : (-1 / ι w₂) ^ 2 + algebraMap K L W.a₁ * (ι f₁ / ι w₁) * (-1 / ι w₂) +
        algebraMap K L W.a₃ * (-1 / ι w₂) =
        (ι f₁ / ι w₁) ^ 3 + algebraMap K L W.a₂ * (ι f₁ / ι w₁) ^ 2 +
        algebraMap K L W.a₄ * (ι f₁ / ι w₁) + algebraMap K L W.a₆ := by
      have h2e : (-1 / ι w₂) ^ 2 + algebraMap K L W.a₁ * (ι f₂ / ι w₂) * (-1 / ι w₂) +
          algebraMap K L W.a₃ * (-1 / ι w₂) =
          (ι f₂ / ι w₂) ^ 3 + algebraMap K L W.a₂ * (ι f₂ / ι w₂) ^ 2 +
          algebraMap K L W.a₄ * (ι f₂ / ι w₂) + algebraMap K L W.a₆ :=
        (Affine.equation_iff _ _).mp (formalPt_equation W h₂ hf₂)
      rwa [← hxe] at h2e
    have hdiff : (-1 / ι w₂ - -1 / ι w₁) *
        (-1 / ι w₂ - (-(-1 / ι w₁) - algebraMap K L W.a₁ * (ι f₁ / ι w₁) -
          algebraMap K L W.a₃)) = 0 := by linear_combination he2 - he1
    rcases mul_eq_zero.mp hdiff with hy1 | hy2
    · exact heq (formalPt_eq_of_x_div_y W hW h₂ hf₂ h₁ hf₁ (by
        simp only [fPt, Point.some.injEq]
        exact ⟨hxe.symm, sub_eq_zero.mp hy1⟩))
    · obtain ⟨hfi0, hfi_ne, hneg⟩ := formalPt_neg W hW h₁ hf₁
      exact hinv (formalPt_eq_of_x_div_y W hW h₂ hf₂ hfi0 hfi_ne (by
        refine (?_ : _ = -fPt W hW h₁ hf₁).trans hneg
        simp only [fPt, Point.neg_some,
          Point.some.injEq, Affine.negY]
        exact ⟨hxe.symm, sub_eq_zero.mp hy2⟩))
  have hnu_ne : ι nu ≠ 0 := fun hn0 => hx_ne <| by
    have hnu0 : nu = 0 := hinj (hn0.trans (map_zero _).symm)
    rw [hnu0, add_zero] at hw₁_lin hw₂_lin
    rw [div_eq_div_iff hw₁_ne hw₂_ne, hw₁_lin, hw₂_lin, map_mul, map_mul]; ring
  let num : R := pC W.a₁ * lam + pC W.a₃ * lam ^ 2 +
    pC W.a₂ * nu + pC (2 * W.a₄) * lam * nu +
    pC (3 * W.a₆) * lam ^ 2 * nu
  let den : R := pC W.a₂ * lam + pC W.a₄ * lam ^ 2 +
    pC W.a₆ * lam ^ 3
  let z₃ : R := -f₁ - f₂ - num * gInv (-den)
  have hden0 : pCC den = 0 := by
    have hlam0' : pCC lam = 0 := hlam0
    simp [den, hlam0', sq, pow_three]
  have hden_mul : (1 + den) * gInv (-den) = 1 := by
    have hm := geomInvOneSub_mul (show pCC (-den) = 0 by simp [hden0])
    rwa [sub_neg_eq_add] at hm
  have h1den_ne : ι (1 + den) ≠ 0 :=
    mt (fun h => hinj (h.trans (map_zero _).symm)) fun hc =>
      zero_ne_one (by rw [hc, zero_mul] at hden_mul; exact hden_mul)
  have hf₃_z3 : f₃ = pSb z₃ (fInv W) := by
    change mSb ![f₁, f₂]
      (mSb (fun _ : Unit => _) (fInv W)) = _
    rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.const (hasSubst_of_cc (constantCoeff_formalZ3 W))) hhs]
    congr 1; funext _
    refine (congr_fun (MvPowerSeries.coe_substAlgHom hhs) _).symm.trans ?_
    change σ _ = z₃
    have hsw0 : σ (pSb (mX 0) (wW W)) = w₁ := hsw 0
    have hginv : ∀ a : MvPowerSeries (Fin 2) K, mCC a = 0 →
        σ (mgInv a) = gInv (-σ a) := fun a ha => by
      have ha' : pCC (-σ a) = 0 := by
        rw [map_neg, neg_eq_zero, show σ a = mSb ![f₁, f₂] a from
          congr_fun (MvPowerSeries.coe_substAlgHom hhs) a]
        exact cc_msub0 h₁ h₂ ha
      have hm : (1 + σ a) * gInv (-σ a) = 1 := by
        have := geomInvOneSub_mul ha'; rwa [sub_neg_eq_add] at this
      exact mul_left_cancel₀ (a := 1 + σ a)
        (fun hc => zero_ne_one (α := R) (by rw [hc, zero_mul] at hm; exact hm))
        (by
          have e1 := congr_arg σ (mvGeomInvOneAdd_mul ha)
          rw [map_mul, map_add, map_one] at e1; exact e1.trans hm.symm)
    have hden_cc0 : mCC
        (mC W.a₂ * fLam W + mC W.a₄ * fLam W ^ 2 +
          mC W.a₆ * fLam W ^ 3) = 0 := by
      simp [cc_fLam W, sq, pow_three]
    simp only [z₃, num, den, nu, map_sub, map_neg, map_add, map_mul, map_pow,
      hginv _ hden_cc0, hσ_lam, hσX0, hσX1, hσC, hsw0]
  have hlam0' : pCC lam = 0 := hlam0
  have hw₁0 : pCC w₁ = 0 :=
    cc_sub0 h₁ (cc_wW W)
  have hnu0 : pCC nu = 0 := by simp [nu, hw₁0, h₁, hlam0']
  have hz₃0 : pCC z₃ = 0 := by
    simp [z₃, num, h₁, h₂, hlam0', hnu0, sq]
  let c₁ := pC W.a₁ * nu + pC (2 * W.a₃) * lam * nu +
    pC W.a₄ * nu ^ 2 + pC (3 * W.a₆) * lam * nu ^ 2 - lam
  let c₀ := pC W.a₃ * nu ^ 2 + pC W.a₆ * nu ^ 3 - nu
  have hnum_rw : num = pC W.a₁ * lam + pC W.a₃ * lam ^ 2 +
      pC W.a₂ * nu + 2 * pC W.a₄ * lam * nu +
      3 * pC W.a₆ * lam ^ 2 * nu := by
    dsimp only [num]; simp only [map_mul, map_ofNat]
  have hc1_rw : c₁ = pC W.a₁ * nu + 2 * pC W.a₃ * lam * nu +
      pC W.a₄ * nu ^ 2 + 3 * pC W.a₆ * lam * nu ^ 2 - lam := by
    dsimp only [c₁]; simp only [map_mul, map_ofNat]
  have hr1 : (1 + den) * f₁ ^ 3 + num * f₁ ^ 2 + c₁ * f₁ + c₀ = 0 :=
    (formalPt_cubic_root _ _ _ _ _ lam nu den num c₁ c₀ f₁ w₁ rfl hnum_rw hc1_rw rfl
      hw₁_lin).trans (sub_eq_zero.mpr (sub_wW_eq W h₁).symm)
  have hr2 : (1 + den) * f₂ ^ 3 + num * f₂ ^ 2 + c₁ * f₂ + c₀ = 0 :=
    (formalPt_cubic_root _ _ _ _ _ lam nu den num c₁ c₀ f₂ w₂ rfl hnum_rw hc1_rw rfl
      hw₂_lin).trans (sub_eq_zero.mpr (sub_wW_eq W h₂).symm)
  have hz3_sum : (1 + den) * (f₁ + f₂ + z₃) = -num := by
    have hs : f₁ + f₂ + z₃ = -(gInv (-den) * num) := by
      dsimp only [z₃]; rw [mul_comm num]; abel
    rw [hs, mul_neg, ← mul_assoc, hden_mul, one_mul]
  obtain ⟨hr3, hv_wprod⟩ := formalPt_vieta_of_roots
    (pC W.a₁) (pC W.a₂) (pC W.a₃)
    (pC W.a₄) (pC W.a₆)
    lam nu f₁ f₂ z₃ w₁ w₂ (lam * z₃ + nu) (1 + den) num c₁ c₀
    (sub_ne_zero.mpr heq) hw₁_lin hw₂_lin rfl hr1 hr2 hz3_sum rfl hnum_rw hc1_rw rfl
  let w₃ : R := lam * z₃ + nu
  have hw₃_eq : w₃ = pSb z₃ (wW W) :=
    weierstrassW_mv_unique W (show mCC z₃ = 0 from hz₃0)
      (by change pCC w₃ = 0; rw [map_add, map_mul, hlam0', hnu0, zero_mul, add_zero])
      (eq_of_sub_eq_zero ((formalPt_cubic_root (pC W.a₁) (pC W.a₂) (pC W.a₃)
        (pC W.a₄) (pC W.a₆) lam nu den num c₁ c₀ z₃ w₃
        rfl hnum_rw hc1_rw rfl rfl).symm.trans hr3)).symm
  have hz₃_ne : z₃ ≠ 0 := fun hk => hnu_ne <| by
    have hw0 : pSb (0 : R) (wW W) = 0 := by
      ext n; change mCf _ _ = 0
      rw [coeff_subst_eq_sum (show mCC (0 : R) = 0 from map_zero _)]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k with
      | zero => simp [pCf0,
          cc_wW]
      | succ m => rw [zero_pow (Nat.succ_ne_zero m), map_zero, mul_zero]
    have : nu = 0 := by simpa [w₃, hk, hw0] using hw₃_eq
    simp [this]
  exact formalPt_add_ps_chord_fin W hW h₁ hf₁ h₂ hf₂ hz₃0 hz₃_ne hf₃_z3
    hw₁_lin hw₂_lin hw₃_eq hnu_ne h1den_ne hx_ne hv_wprod.1 hv_wprod.2

private lemma fPt_add_ps {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    {f₁ f₂ : PowerSeries K}
    (h₁ : pCC f₁ = 0) (hf₁ : f₁ ≠ 0)
    (h₂ : pCC f₂ = 0) (hf₂ : f₂ ≠ 0) :
    let f₃ : PowerSeries K := mSb ![f₁, f₂] (FGL W)
    if hf₃ : f₃ = 0 then
      fPt W hW h₁ hf₁ + fPt W hW h₂ hf₂ = 0
    else
      fPt W hW h₁ hf₁ + fPt W hW h₂ hf₂ =
        fPt W hW
          (cc_msub0 h₁ h₂ (cc_fgl W)) hf₃ := by
  intro f₃
  have hinv_law : mSb ![pX, fInv W] (FGL W) =
      (0 : PowerSeries K) := by
    obtain ⟨hend, hc1⟩ := fge_fadd W hW (fge_id W)
      (fge_fInv W hW)
    exact fge_eq_cf1 W
      hend (fge_zero W hW)
      (by rw [hc1, PowerSeries.coeff_one_X, coeff_one_formalInv, add_neg_cancel, map_zero])
  have h1_law : nFE W 1 = (pX : PowerSeries K) := by
    change mSb ![(0 : PowerSeries K), pX] (FGL W) = _
    obtain ⟨he, hc⟩ := fge_fadd W hW (fge_zero W hW)
      (fge_id W)
    exact fge_eq_cf1 W
      he (fge_id W) (by simpa using hc)
  by_cases heq : f₂ = f₁
  · subst f₂
    have hd2_eq : f₃ = pSb f₁ (iFE W 2) := by
      have hd2_def : iFE W 2 =
          mSb ![pX, pX] (FGL W) := by
        change mSb ![nFE W 1, pX] (FGL W) = _
        rw [h1_law]
      rw [hd2_def]
      change mSb ![f₁, f₁] (FGL W) =
        mSb (fun _ : Unit => f₁)
          (mSb ![pX, pX] (FGL W))
      have hz0 : pCC (pX : PowerSeries K) = 0 := pCCX
      rw [MvPowerSeries.subst_comp_subst_apply (mhs_pair hz0 hz0)
        (PowerSeries.HasSubst.const (hasSubst_of_cc h₁))]
      congr 1; funext i; fin_cases i <;>
        exact (PowerSeries.subst_X (hasSubst_of_cc h₁)).symm
    have hd2_cc : pCC (iFE W 2) = 0 :=
      (iFE_spec W hW 2).1.1
    have hd2_ne : iFE W 2 ≠ 0 := fun hk => (two_ne_zero (α := K)) <| by
      have hc : pCf 1 (iFE W 2) = (2 : K) :=
        by simpa using (iFE_spec W hW 2).2
      rw [hk, map_zero] at hc; exact hc.symm
    have hinj1 := subst_one_inj h₁ hf₁
    have hf₃_ne : f₃ ≠ 0 := by
      rw [hd2_eq]; exact fun hk => hd2_ne (hinj1 (by rw [map_zero, MvPowerSeries.coe_substAlgHom]; exact hk))
    rw [dif_neg hf₃_ne]
    have hau : ∀ _ : Unit, pCC f₁ = 0 := fun _ => h₁
    let τ := liftSubstAlgHom hau hinj1
    have hdbl := congr_arg (Point.map (R := K) (S := K) τ)
      (formalPt_dbl W hW)
    rw [map_add] at hdbl
    have hz0 : mCC (pX : PowerSeries K) = 0 := pCCX
    have hz_ne : (pX : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
    have hX1 : mSb (fun _ : Unit => f₁) (pX : PowerSeries K) = f₁ :=
      PowerSeries.subst_X (hasSubst_of_cc h₁)
    have e1 : Point.map (R := K) (S := K) τ (fPt W hW hz0 hz_ne) =
        fPt W hW h₁ hf₁ :=
      (liftSubstAlgHom_formalPt W hW hau hinj1 hz0 hz_ne).trans
        (by simp only [fPt, hX1])
    have e2 : Point.map (R := K) (S := K) τ
        (fPt W hW hd2_cc hd2_ne) =
        fPt W hW (cc_msub0 h₁ h₁ (cc_fgl W))
          hf₃_ne :=
      (liftSubstAlgHom_formalPt W hW hau hinj1 hd2_cc hd2_ne).trans
        (by
          have hd2_eq' : mSb (fun _ : Unit => f₁) (iFE W 2) =
              mSb ![f₁, f₁] (FGL W) := hd2_eq.symm
          simp only [fPt, hd2_eq'])
    exact (congr_arg₂ (· + ·) e1.symm e1.symm).trans (hdbl.trans e2)
  · by_cases hinv : f₂ = pSb f₁ (fInv W)
    · have hf₃_zero : f₃ = 0 := by
        have hcomp : f₃ = pSb f₁
            (mSb ![pX, fInv W] (FGL W)) := by
          have hz0 : pCC (pX : PowerSeries K) = 0 := pCCX
          change mSb ![f₁, f₂] (FGL W) =
            mSb (fun _ : Unit => f₁) _
          rw [MvPowerSeries.subst_comp_subst_apply
            (mhs_pair hz0 (cc_fInv W))
            (PowerSeries.HasSubst.const (hasSubst_of_cc h₁))]
          congr 1; funext i; fin_cases i
          · exact (PowerSeries.subst_X (hasSubst_of_cc h₁)).symm
          · change f₂ = pSb f₁ (fInv W); exact hinv
        rw [hcomp, hinv_law, ← PowerSeries.coe_substAlgHom (S := K) (hasSubst_of_cc h₁), map_zero]
      rw [dif_pos hf₃_zero]
      obtain ⟨hfi0, hfi_ne, hneg⟩ := formalPt_neg W hW h₁ hf₁
      have he2 : fPt W hW h₂ hf₂ = fPt W hW hfi0 hfi_ne := by
        simp only [fPt, hinv]
      rw [he2, ← hneg, add_neg_cancel]
    · have hch := formalPt_add_ps_chord W hW h₁ hf₁ h₂ hf₂ heq hinv
      dsimp only at hch; split_ifs with hf₃ <;> [rw [dif_pos hf₃] at hch; rw [dif_neg hf₃] at hch] <;> exact hch

private lemma zsmul_formalPt {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (n : ℤ)
    {f : PowerSeries K} (hf0 : pCC f = 0) (hf_ne : f ≠ 0) :
    if hn : n = 0 then n • fPt W hW hf0 hf_ne = 0
    else
      have hfn0 : mCC (pSb f (iFE W n)) = 0 :=
        cc_sub0 hf0 (iFE_spec W hW n).1.1
      have hfn_ne : (pSb f (iFE W n) : PowerSeries K) ≠ 0 := fun hk => by
        have hin0 : iFE W n = 0 :=
          subst_one_eq_zero hf0 hf_ne hk
        have hc : pCf 1 (iFE W n) = (n : K) :=
          (iFE_spec W hW n).2
        rw [hin0, map_zero] at hc
        exact hn (Int.cast_eq_zero.mp hc.symm)
      n • fPt W hW hf0 hf_ne = fPt W hW hfn0 hfn_ne := by
  have hnat : ∀ k : ℕ, k ≠ 0 →
      ∃ (hk0 : mCC (pSb f (nFE W k)) = 0)
        (hk_ne : (pSb f (nFE W k) : PowerSeries K) ≠ 0),
        (k : ℕ) • fPt W hW hf0 hf_ne = fPt W hW hk0 hk_ne := by
    intro k
    induction k with
    | zero => intro h; exact absurd rfl h
    | succ m ih =>
      intro _
      have hm_spec := nFE_spec W hW (m + 1)
      have hk0 : mCC (pSb f (nFE W (m + 1))) = 0 :=
        cc_sub0 hf0 hm_spec.1.1
      have hk_ne : (pSb f (nFE W (m + 1)) : PowerSeries K) ≠ 0 :=
        fun hk => (Nat.cast_ne_zero (R := K).mpr (Nat.succ_ne_zero m)) <| by
          have := subst_one_eq_zero hf0 hf_ne hk
          simpa [this] using hm_spec.2.symm
      refine ⟨hk0, hk_ne, ?_⟩
      cases m with
      | zero =>
        rw [one_nsmul]
        have h1 : nFE W 1 = pX := by
          change mSb ![(0 : PowerSeries K), pX] (FGL W) = _
          obtain ⟨he, hc⟩ := fge_fadd W hW (fge_zero W hW)
            (fge_id W)
          exact fge_eq_cf1 W
            he (fge_id W) (by simpa using hc)
        have h1f : pSb f (nFE W 1) = f := by
          rw [h1]; exact PowerSeries.subst_X (hasSubst_of_cc hf0)
        simp only [fPt, h1f]
      | succ r =>
        obtain ⟨hr0, hr_ne, ihr⟩ := ih (Nat.succ_ne_zero r)
        rw [succ_nsmul, ihr]
        have hstep := fPt_add_ps W hW hr0 hr_ne hf0 hf_ne
        have heq_s : mSb
            ![pSb f (nFE W (r + 1)), f] (FGL W) =
            pSb f (nFE W (r + 2)) := by
          symm
          change mSb (fun _ : Unit => f)
            (mSb ![nFE W (r + 1), pX] (FGL W)) = _
          rw [MvPowerSeries.subst_comp_subst_apply
            (mhs_pair (nFE_spec W hW (r + 1)).1.1 pCCX)
            (PowerSeries.HasSubst.const (hasSubst_of_cc hf0))]
          congr 1; funext i; fin_cases i
          · rfl
          · exact PowerSeries.subst_X (hasSubst_of_cc hf0)
        have hne_s : mSb
            ![pSb f (nFE W (r + 1)), f] (FGL W) ≠ 0 := by
          rw [heq_s]; exact hk_ne
        dsimp only at hstep; rw [dif_neg hne_s] at hstep
        refine hstep.trans ?_
        simp only [fPt, heq_s]
  cases n with
  | ofNat k =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hn : (Int.ofNat k : ℤ) ≠ 0 := by simp [hk]
      rw [dif_neg hn]
      obtain ⟨hk0, hk_ne, he⟩ := hnat k hk
      have hzs : (Int.ofNat k : ℤ) • fPt W hW hf0 hf_ne =
          (k : ℕ) • fPt W hW hf0 hf_ne := natCast_zsmul _ k
      exact hzs.trans he
  | negSucc k =>
    have hn : Int.negSucc k ≠ 0 := Int.negSucc_ne_zero k
    rw [dif_neg hn, negSucc_zsmul]
    obtain ⟨hk0, hk_ne, he⟩ := hnat (k + 1) (Nat.succ_ne_zero k)
    rw [he]
    obtain ⟨hfi0, hfi_ne, hneg⟩ := formalPt_neg W hW hk0 hk_ne
    refine hneg.trans ?_
    have hcomp : pSb (pSb f (nFE W (k + 1))) (fInv W) =
        pSb f (iFE W (Int.negSucc k)) :=
      (PowerSeries.subst_comp_subst_apply
        (hasSubst_of_cc (nFE_spec W hW (k + 1)).1.1) (hasSubst_of_cc hf0)
        (fInv W)).symm
    simp only [fPt, hcomp]

private lemma fr_mem_base_of_aeval_eq_zero {L : Type*} [Field L]
    {s : FractionRing (PowerSeries L)} {P : Polynomial L} (hP : P ≠ 0)
    (hroot : Polynomial.aeval s P = 0) :
    ∃ c : L, s = algebraMap L _ c := by
  by_cases hs : s = 0
  · exact ⟨0, by rw [hs, map_zero]⟩
  · have hge : ∀ h : s ≠ 0, 0 ≤ frOrd h := fun h => by
      by_contra hlt; push Not at hlt
      have hdom : ∀ (Q : Polynomial L), Q ≠ 0 →
          ∃ hQ : Polynomial.aeval s Q ≠ 0, frOrd hQ = (Q.natDegree : ℤ) * frOrd h := by
        intro Q; induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
        | h n ih =>
          intro hQ
          have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
          have hc_ne : algebraMap L (FractionRing (PowerSeries L)) Q.leadingCoeff ≠ 0 :=
            fun hk => hlc ((algebraMap L _).injective (hk.trans (map_zero _).symm))
          have hc_ord : frOrd hc_ne = 0 :=
            frOrd_unique hc_ne (k := 0) (u := pC Q.leadingCoeff)
              (by simpa using hlc) (by simp; rfl)
          have hl_ne : algebraMap L _ Q.leadingCoeff * s ^ n ≠ 0 :=
            mul_ne_zero hc_ne (pow_ne_zero n h)
          have hl_ord : frOrd hl_ne = (n : ℤ) * frOrd h := by
            rw [frOrd_mul hc_ne (pow_ne_zero n h), hc_ord, zero_add, frOrd_pow h n]
          let R := Q.eraseLead
          have haev : Polynomial.aeval s Q =
              algebraMap L _ Q.leadingCoeff * s ^ n + Polynomial.aeval s R := by
            conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow Q, hn]
            simp [R, add_comm]
          by_cases hR : R = 0
          · refine ⟨by rw [haev, hR, map_zero, add_zero]; exact hl_ne, ?_⟩
            obtain ⟨u, hu, eu⟩ := (frFactor hl_ne).choose_spec
            exact (frOrd_unique _ hu (by rw [haev, hR, map_zero, add_zero]; exact eu)).trans hl_ord
          · have hRlt : R.natDegree < n := by
              rw [← hn]
              exact (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero Q).resolve_right hR
            obtain ⟨hRe, hRo⟩ := ih R.natDegree hRlt R rfl hR
            have hlt' : frOrd hl_ne < frOrd hRe := by rw [hl_ord, hRo]; nlinarith
            obtain ⟨hsum, hsord⟩ := frOrd_add_of_lt hl_ne hRe hlt'
            refine ⟨by rw [haev]; exact hsum, ?_⟩
            obtain ⟨u, hu, eu⟩ := (frFactor hsum).choose_spec
            exact (frOrd_unique _ hu (by rw [haev]; exact eu)).trans ((hsord hsum).trans hl_ord)
      exact (hdom P hP).1 hroot
    obtain ⟨f, hf, _⟩ := exists_ps_of_frOrd_nonneg hge
    let c := pCC f
    refine ⟨c, ?_⟩
    rw [← hf]
    change algebraMap (PowerSeries L) _ f = algebraMap (PowerSeries L) _ (pC c)
    refine congr_arg _ ?_
    have hfps : Polynomial.aeval f P = 0 :=
      frInj (PowerSeries L) (FractionRing (PowerSeries L)) <| by
        rw [map_zero, ← hroot, ← hf]
        have hae : ∀ Q : Polynomial L,
            algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (Polynomial.aeval f Q) =
              Polynomial.aeval (algebraMap (PowerSeries L) _ f) Q := fun Q => by
          induction Q using Polynomial.induction_on' with
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
          | monomial n a =>
            simp only [Polynomial.aeval_monomial, map_mul, map_pow]
            exact congr_arg (· * algebraMap (PowerSeries L) _ f ^ n) rfl
        exact hae P
    by_contra hne
    have hsub : f - pC c ≠ 0 := sub_ne_zero.mpr hne
    have hkill : ∀ (m : ℕ) (Q : Polynomial L), Q.natDegree ≤ m →
        Polynomial.aeval f Q = 0 → Q = 0 := by
      intro m; induction m with
      | zero =>
        intro Q hQm hQ0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQm)] at hQ0 ⊢
        have hc0 := congr_arg pCC hQ0
        simp at hc0; simp [hc0]
      | succ k ih =>
        intro Q hQm hQ0
        by_cases hQ : Q = 0
        · exact hQ
        · have hrc : Polynomial.IsRoot Q c := by
            change Polynomial.eval c Q = 0
            have h0c := congr_arg pCC hQ0
            rw [map_zero] at h0c; rw [← h0c]; symm
            have hce : ∀ R : Polynomial L,
                pCC (Polynomial.aeval f R) = Polynomial.eval c R := fun R => by
              induction R using Polynomial.induction_on' with
              | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
              | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, c]
            exact hce Q
          obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hrc
          have hT_ne : T ≠ 0 := fun hk => hQ (by rw [hT, hk, mul_zero])
          have hTf : Polynomial.aeval f T = 0 := by
            rw [hT, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hQ0
            exact (mul_eq_zero.mp hQ0).resolve_left hsub
          have hdeg : Q.natDegree = T.natDegree + 1 := by
            rw [hT, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hT_ne,
              Polynomial.natDegree_X_sub_C, add_comm]
          exact absurd (ih T (by omega) hTf) hT_ne
    exact hP (hkill P.natDegree P le_rfl hfps)

private lemma mvPoly_mod_weierstrass {K : Type*} [Field K] (W : WeierstrassCurve K)
    (q : MvPolynomial (Fin 2) K) :
    ∃ A B : Polynomial K, ∀ (L : Type*) [Field L] [Algebra K L] (x y : L),
      (W.toAffine.baseChange L).Equation x y →
      mpE ![x, y] (mpM (algebraMap K L) q) =
        Polynomial.aeval x A + Polynomial.aeval x B * y := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 0, fun L _ _ x y _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨A₁, B₁, h₁⟩ := hp; obtain ⟨A₂, B₂, h₂⟩ := hr
    exact ⟨A₁ + A₂, B₁ + B₂, fun L _ _ x y he => by
      simp only [map_add, h₁ L x y he, h₂ L x y he,
        map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨A, B, hAB⟩ := hp
    fin_cases i
    · exact ⟨A * Polynomial.X, B * Polynomial.X, fun L _ _ x y he => by
        rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X,
          show (![x, y] : Fin 2 → L) ((fun j => j) ⟨0, by omega⟩) = x from rfl, hAB L x y he,
          map_mul, map_mul, Polynomial.aeval_X]; ring⟩
    · refine ⟨B * (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
          Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆),
        A - B * (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃),
        fun L _ _ x y he => ?_⟩
      have hwe : y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y =
          x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x +
            algebraMap K L W.a₆ := (Affine.equation_iff x y).mp he
      rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X,
        show (![x, y] : Fin 2 → L) ((fun j => j) ⟨1, by omega⟩) = y from rfl, hAB L x y he]
      simp only [map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination Polynomial.aeval x B * hwe

private lemma eq_zero_of_open_vanish {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic)
    (δ : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point)
    (hnat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
      (σ : L₁ →ₐ[K] L₂) (P : (W.toAffine.baseChange L₁).Point),
      δ L₂ (Point.map (R := K) (S := K) σ P) =
        Point.map (R := K) (S := K) σ (δ L₁ P))
    (q : MvPolynomial (Fin 2) K)
    (hqG : mpE
      ![algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) pX /
          algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W),
        -1 / algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W)]
      (mpM (algebraMap K (FractionRing (PowerSeries K))) q) ≠ 0)
    (hvan : ∀ (L : Type) [Field L] [Algebra K L] (x y : L)
      (h : (W.toAffine.baseChange L).Nonsingular x y),
      mpE ![x, y] (mpM (algebraMap K L) q) ≠ 0 →
      δ L (Point.some x y h) = 0)
    (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point) :
    δ L P = 0 := by
  obtain ⟨A, B, hAB⟩ := mvPoly_mod_weierstrass W q
  let R : Polynomial K := A ^ 2 - (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃) * A * B -
    B ^ 2 * (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
      Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆)
  have hR_zero_of : ∀ (M : Type) [Field M] [Algebra K M] (x y : M),
      (W.toAffine.baseChange M).Equation x y →
      mpE ![x, y] (mpM (algebraMap K M) q) = 0 →
      Polynomial.aeval x R = 0 := fun M _ _ x y he h0 => by
    have hwe : y ^ 2 + algebraMap K M W.a₁ * x * y + algebraMap K M W.a₃ * y =
        x ^ 3 + algebraMap K M W.a₂ * x ^ 2 + algebraMap K M W.a₄ * x +
          algebraMap K M W.a₆ := (Affine.equation_iff x y).mp he
    have h0' : Polynomial.aeval x A + Polynomial.aeval x B * y = 0 := (hAB M x y he).symm.trans h0
    simp only [R, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination h0' * (Polynomial.aeval x A + Polynomial.aeval x B *
        (-y - algebraMap K M W.a₁ * x - algebraMap K M W.a₃)) +
      Polynomial.aeval x B ^ 2 * hwe
  have hR_ne : R ≠ 0 := by
    let Lg := FractionRing (PowerSeries K)
    let ιg := algebraMap (PowerSeries K) Lg
    let xg : Lg := ιg pX / ιg (wW W)
    let yg : Lg := -1 / ιg (wW W)
    have hnsg : (W.toAffine.baseChange Lg).Nonsingular xg yg :=
      genPt_ns W hW
    have hfac : Polynomial.aeval xg R =
        (Polynomial.aeval xg A + Polynomial.aeval xg B * yg) *
        (Polynomial.aeval xg A + Polynomial.aeval xg B *
          (-yg - algebraMap K Lg W.a₁ * xg - algebraMap K Lg W.a₃)) := by
      have hwe : yg ^ 2 + algebraMap K Lg W.a₁ * xg * yg + algebraMap K Lg W.a₃ * yg =
          xg ^ 3 + algebraMap K Lg W.a₂ * xg ^ 2 + algebraMap K Lg W.a₄ * xg +
            algebraMap K Lg W.a₆ := (Affine.equation_iff xg yg).mp hnsg.left
      simp only [R, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination Polynomial.aeval xg B ^ 2 * hwe
    have hf1 : Polynomial.aeval xg A + Polynomial.aeval xg B * yg ≠ 0 := by
      rw [← hAB Lg xg yg hnsg.left]; exact hqG
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra hk; push Not at hk; apply hf1; simp [hk.1, hk.2]
    obtain ⟨hxg, hyg, hxgo, hygo⟩ := frOrd_gen_x_y W
    have hf2 : Polynomial.aeval xg A + Polynomial.aeval xg B *
        (-yg - algebraMap K Lg W.a₁ * xg - algebraMap K Lg W.a₃) ≠ 0 := by
      let A' : Polynomial K := A - B * (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃)
      have hrw : Polynomial.aeval xg A + Polynomial.aeval xg B *
          (-yg - algebraMap K Lg W.a₁ * xg - algebraMap K Lg W.a₃) =
          Polynomial.aeval xg A' + Polynomial.aeval xg (-B) * yg := by
        simp only [A', map_sub, map_add, map_mul, map_neg, Polynomial.aeval_X,
          Polynomial.aeval_C]; ring
      rw [hrw]
      by_cases hB0 : B = 0
      · simp only [A', hB0, zero_mul, sub_zero, neg_zero, map_zero, add_zero]
        exact (frOrd_poly_eval (x := xg) hxg hxgo (hAB_ne.resolve_right (not_not.mpr hB0))).1
      · by_cases hA'0 : A' = 0
        · simp only [hA'0, map_zero, zero_add, map_neg]
          exact mul_ne_zero (neg_ne_zero.mpr (frOrd_poly_eval hxg hxgo hB0).1) hyg
        · obtain ⟨h1, ho1⟩ := frOrd_poly_eval hxg hxgo hA'0
          obtain ⟨h2, ho2⟩ := frOrd_poly_eval hxg hxgo (neg_ne_zero.mpr hB0)
          have h2y : Polynomial.aeval xg (-B) * yg ≠ 0 := mul_ne_zero h2 hyg
          have ho2y : frOrd h2y = -(2 * ((-B).natDegree : ℤ)) - 3 := by
            rw [frOrd_mul h2 hyg, ho2, hygo]; ring
          rcases lt_or_gt_of_ne (show frOrd h1 ≠ frOrd h2y by rw [ho1, ho2y]; omega) with hlt | hgt
          · exact (frOrd_add_of_lt h1 h2y hlt).1
          · rw [add_comm]; exact (frOrd_add_of_lt h2y h1 hgt).1
    exact fun hR0 => mul_ne_zero hf1 hf2 (by rw [← hfac, hR0, map_zero])
  cases P with
  | zero => exact (δ L).map_zero
  | some x₀ y₀ h₀ =>
    let W_L : WeierstrassCurve L := W.map (algebraMap K L)
    have hWL : W_L.IsElliptic := by
      obtain ⟨u, hu⟩ := hW.isUnit
      exact ⟨⟨Units.map (algebraMap K L).toMonoidHom u,
        by simp [W_L, WeierstrassCurve.map_Δ, hu]⟩⟩
    let L' : Type := FractionRing (PowerSeries L)
    let _ : Algebra K L' := RingHom.toAlgebra ((algebraMap L L').comp (algebraMap K L))
    have hcomp_alg : ∀ a : K, algebraMap L L' (algebraMap K L a) = algebraMap K L' a :=
      fun _ => rfl
    have haev_map : ∀ (z : L'), Polynomial.aeval z (Polynomial.map (algebraMap K L) R) =
        Polynomial.aeval z R := fun z => by
      induction R using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
      | monomial n a => simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, hcomp_alg]
    let ιL : L →ₐ[K] L' := { algebraMap L L' with commutes' := fun _ => rfl }
    let ιps := algebraMap (PowerSeries L) L'
    let xG : L' := ιps pX / ιps (wW W_L)
    let yG : L' := -1 / ιps (wW W_L)
    obtain ⟨hxG, _, hxGo, _⟩ := frOrd_gen_x_y W_L
    have hnsG_WL : (W_L.toAffine.baseChange L').Nonsingular xG yG :=
      genPt_ns W_L hWL
    have hnsG : (W.toAffine.baseChange L').Nonsingular xG yG :=
      ns_of_eq W hW <| by
        rw [Affine.equation_iff]
        have := (Affine.equation_iff xG yG).mp hnsG_WL.left
        simpa [W_L, ← hcomp_alg] using this
    have hnot_const_xG : ∀ c : L, xG ≠ algebraMap L L' c := fun c hc => by
      by_cases hc0 : c = 0
      · exact hxG (hc.trans (by rw [hc0, map_zero]))
      · have hco : frOrd (show algebraMap L L' c ≠ 0 from hc ▸ hxG) = 0 :=
          frOrd_unique _ (k := 0) (u := pC c) (by simpa using hc0) (by simp; rfl)
        obtain ⟨u, hu, eu⟩ := (frFactor (show algebraMap L L' c ≠ 0 from hc ▸ hxG)).choose_spec
        have : frOrd hxG = 0 := (frOrd_unique hxG hu (hc.trans eu)).trans hco
        omega
    have hRL_ne : Polynomial.map (algebraMap K L) R ≠ 0 :=
      fun h0 => hR_ne ((Polynomial.map_injective _ (algebraMap K L).injective)
        (h0.trans (Polynomial.map_zero _).symm))
    let ptGL : (W.toAffine.baseChange L').Point := Point.some xG yG hnsG
    have hqGL : mpE ![xG, yG] (mpM (algebraMap K L') q) ≠ 0 := fun hk => by
      have hrr : Polynomial.aeval xG (Polynomial.map (algebraMap K L) R) = 0 := by
        rw [haev_map]; exact hR_zero_of L' xG yG hnsG.left hk
      obtain ⟨c, hc⟩ := fr_mem_base_of_aeval_eq_zero hRL_ne hrr
      exact hnot_const_xG c hc
    have hδG : δ L' ptGL = 0 := hvan L' xG yG hnsG hqGL
    let P' : (W.toAffine.baseChange L').Point :=
      Point.map (R := K) (S := K) ιL
        (Point.some x₀ y₀ h₀)
    have hsum_some : ∃ (x₃ y₃ : L') (h₃ : (W.toAffine.baseChange L').Nonsingular x₃ y₃),
        P' + ptGL = Point.some x₃ y₃ h₃ := by
      dsimp only [P', ptGL]; rw [Point.map_some]
      exact ⟨_, _, _, Point.add_of_X_ne (fun hk => hnot_const_xG x₀ hk.symm)⟩
    obtain ⟨x₃, y₃, h₃, hsum⟩ := hsum_some
    have hq3 : mpE ![x₃, y₃] (mpM (algebraMap K L') q) ≠ 0 := fun hk => by
      have hrr : Polynomial.aeval x₃ (Polynomial.map (algebraMap K L) R) = 0 := by
        rw [haev_map]; exact hR_zero_of L' x₃ y₃ h₃.left hk
      obtain ⟨t, ht⟩ := fr_mem_base_of_aeval_eq_zero hRL_ne hrr
      let Qy : Polynomial L := Polynomial.X ^ 2 +
        Polynomial.C (algebraMap K L W.a₁ * t + algebraMap K L W.a₃) * Polynomial.X -
        Polynomial.C (t ^ 3 + algebraMap K L W.a₂ * t ^ 2 + algebraMap K L W.a₄ * t +
          algebraMap K L W.a₆)
      have hQy_ne : Qy ≠ 0 := fun h0 => one_ne_zero (α := L) <| by
        have := congr_arg (fun p : Polynomial L => p.coeff 2) h0
        simp only [Qy, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        norm_num at this
      have hQy_root : Polynomial.aeval y₃ Qy = 0 := by
        have hwe : y₃ ^ 2 + algebraMap K L' W.a₁ * x₃ * y₃ + algebraMap K L' W.a₃ * y₃ =
            x₃ ^ 3 + algebraMap K L' W.a₂ * x₃ ^ 2 + algebraMap K L' W.a₄ * x₃ +
              algebraMap K L' W.a₆ := (Affine.equation_iff x₃ y₃).mp h₃.left
        rw [ht] at hwe
        simp only [Qy, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          hcomp_alg]
        linear_combination hwe
      obtain ⟨s, hs⟩ := fr_mem_base_of_aeval_eq_zero hQy_ne hQy_root
      have hns_ts : (W.toAffine.baseChange L).Nonsingular t s :=
        ns_of_eq W hW <| by
          rw [Affine.equation_iff]
          apply (algebraMap L L').injective
          have hwe := (Affine.equation_iff x₃ y₃).mp h₃.left
          rw [ht, hs] at hwe
          simpa [map_add, map_mul, map_pow, hcomp_alg] using hwe
      have hQ_map : Point.map (R := K) (S := K) ιL
          (Point.some t s hns_ts) = P' + ptGL := by
        rw [hsum, Point.map_some, Point.some.injEq]
        exact ⟨ht.symm, hs.symm⟩
      have hGL_map : ptGL = Point.map (R := K) (S := K) ιL
          (Point.some t s hns_ts -
            Point.some x₀ y₀ h₀) := by
        rw [map_sub, hQ_map]; change ptGL = P' + ptGL - P'; abel
      cases hD : Point.some t s hns_ts -
          Point.some x₀ y₀ h₀ with
      | zero =>
        rw [hD, show (Point.zero : (W.toAffine.baseChange L).Point) = 0 from rfl,
          map_zero] at hGL_map
        exact nomatch hGL_map
      | some a b hab =>
        rw [hD, Point.map_some,
          Point.some.injEq] at hGL_map
        exact hnot_const_xG a hGL_map.1
    have hδ3 : δ L' (P' + ptGL) = 0 := by rw [hsum]; exact hvan L' x₃ y₃ h₃ hq3
    rw [pt_map_add (δ L'), hδG, add_zero] at hδ3
    have hmap0 : Point.map (R := K) (S := K) ιL
        (δ L (Point.some x₀ y₀ h₀)) = 0 := by
      exact (hnat L L' ιL _).symm.trans hδ3
    cases hres : δ L (Point.some x₀ y₀ h₀) with
    | zero => rfl
    | some a b hab =>
      rw [hres, Point.map_some] at hmap0
      exact nomatch hmap0

private lemma ee_neg {K : Type} [Field K] (W : WeierstrassCurve K)
    {α : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point}
    (hα : IsEllipticEnd W α) :
    IsEllipticEnd W (fun L _ _ => -α L) := by
  refine ⟨fun L₁ L₂ _ _ _ _ σ P => by
    simp only [AddMonoidHom.neg_apply, map_neg, hα.1 L₁ L₂ σ P], ?_⟩
  rcases hα.2 with h0 | ⟨p₁, q₁, p₂, q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁₀, hq₂₀⟩, hrat⟩
  · exact Or.inl fun L _ _ P => by simp [h0 L P]
  · let _ := fL₀; let _ := aL₀
    refine Or.inr ⟨p₁, q₁,
      -p₂ * q₁ - mpC W.a₁ * p₁ * q₂ - mpC W.a₃ * q₁ * q₂,
      q₁ * q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁₀, by
        rw [map_mul, map_mul]; exact mul_ne_zero hq₁₀ hq₂₀⟩,
      fun L _ _ x y h h1 h12 => ?_⟩
    rw [map_mul, map_mul] at h12
    have h2 := right_ne_zero_of_mul h12
    obtain ⟨h', heq⟩ := hrat L x y h h1 h2
    have hny : (W.toAffine.baseChange L).negY
        (mpE ![x, y] (mpM (algebraMap K L) p₁) /
          mpE ![x, y] (mpM (algebraMap K L) q₁))
        (mpE ![x, y] (mpM (algebraMap K L) p₂) /
          mpE ![x, y] (mpM (algebraMap K L) q₂)) =
        mpE ![x, y] (mpM (algebraMap K L)
          (-p₂ * q₁ - mpC W.a₁ * p₁ * q₂ - mpC W.a₃ * q₁ * q₂)) /
        mpE ![x, y] (mpM (algebraMap K L) (q₁ * q₂)) := by
      simp only [Affine.negY, map_sub, map_neg,
        map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C]
      change -(_ / _) - algebraMap K L W.a₁ * (_ / _) - algebraMap K L W.a₃ = _
      field_simp [h1, h2]
    refine ⟨hny ▸ (Affine.nonsingular_neg ..).mpr h', ?_⟩
    simp only [AddMonoidHom.neg_apply, heq, Point.neg_some,
      Point.some.injEq]
    exact ⟨trivial, hny⟩

private lemma pt_add_of_Y_ne {F : Type*} [Field F] {W' : Affine F}
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Nonsingular x₁ y₁) (h₂ : W'.Nonsingular x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ ≠ W'.negY x₂ y₂) :
    Point.some _ _ h₁ + Point.some _ _ h₂ =
      Point.some _ _ (Affine.nonsingular_add h₁ h₂ fun hk => hy hk.2) := by
  subst hx; exact Point.add_of_Y_ne hy

private lemma ee_add {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic)
    {α β : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point}
    (hα : IsEllipticEnd W α) (hβ : IsEllipticEnd W β) :
    IsEllipticEnd W (fun L _ _ => α L + β L) := by
  have hnat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
      (σ : L₁ →ₐ[K] L₂) (P : (W.toAffine.baseChange L₁).Point),
      (α L₂ + β L₂) (Point.map (R := K) (S := K) σ P) =
        Point.map (R := K) (S := K) σ ((α L₁ + β L₁) P) :=
    fun L₁ L₂ _ _ _ _ σ P => by
      simp only [AddMonoidHom.add_apply, map_add, hα.1 L₁ L₂ σ P, hβ.1 L₁ L₂ σ P]
  refine ⟨hnat, ?_⟩
  rcases hα.2 with hα0 | ⟨p₁, q₁, p₂, q₂, ⟨L₁, fL₁, aL₁, x₁, y₁, hns₁, hq₁, hq₂⟩, hratα⟩
  · rcases hβ.2 with hβ0 | ⟨r₁, s₁, r₂, s₂, hw, hratβ⟩
    · exact Or.inl fun L _ _ P => by simp [hα0 L P, hβ0 L P]
    · exact Or.inr ⟨r₁, s₁, r₂, s₂, hw, fun L _ _ x y h hs1 hs2 => by
        obtain ⟨h', he⟩ := hratβ L x y h hs1 hs2
        exact ⟨h', by simp [hα0 L, he]⟩⟩
  · rcases hβ.2 with hβ0 | ⟨r₁, s₁, r₂, s₂, ⟨L₂, fL₂, aL₂, x₂, y₂, hns₂, hs₁, hs₂⟩, hratβ⟩
    · exact Or.inr ⟨p₁, q₁, p₂, q₂, ⟨L₁, fL₁, aL₁, x₁, y₁, hns₁, hq₁, hq₂⟩,
        fun L _ _ x y h hp1 hp2 => by
          obtain ⟨h', he⟩ := hratα L x y h hp1 hp2
          exact ⟨h', by simp [hβ0 L, he]⟩⟩
    · let Lg : Type := FractionRing (PowerSeries K)
      let ιg := algebraMap (PowerSeries K) Lg
      let ptG : Fin 2 → Lg := ![ιg pX / ιg (wW W), -1 / ιg (wW W)]
      have hnsG : (W.toAffine.baseChange Lg).Nonsingular (ptG 0) (ptG 1) :=
        genPt_ns W hW
      let evG : MvPolynomial (Fin 2) K → Lg :=
        fun P => mpE ptG (mpM (algebraMap K Lg) P)
      have hq₁G : evG q₁ ≠ 0 := by
        let _ := fL₁; let _ := aL₁; exact eval_genPt_ne_zero W hns₁.left hq₁
      have hq₂G : evG q₂ ≠ 0 := by
        let _ := fL₁; let _ := aL₁; exact eval_genPt_ne_zero W hns₁.left hq₂
      have hs₁G : evG s₁ ≠ 0 := by
        let _ := fL₂; let _ := aL₂; exact eval_genPt_ne_zero W hns₂.left hs₁
      have hs₂G : evG s₂ ≠ 0 := by
        let _ := fL₂; let _ := aL₂; exact eval_genPt_ne_zero W hns₂.left hs₂
      let B : MvPolynomial (Fin 2) K := q₁ * q₂ * s₁ * s₂
      have hBG : evG B ≠ 0 := by
        dsimp only [evG]; simp only [B, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq₁G hq₂G) hs₁G) hs₂G
      let dx : MvPolynomial (Fin 2) K := r₁ * q₁ - p₁ * s₁
      by_cases hdxG : evG dx ≠ 0
      · let mn := (r₂ * q₂ - p₂ * s₂) * q₁ * s₁
        let md := q₂ * s₂ * dx
        let D := q₁ * s₁ * md ^ 2
        let Xn := q₁ * s₁ * mn ^ 2 + mpC W.a₁ * q₁ * s₁ * mn * md -
          mpC W.a₂ * D - p₁ * s₁ * md ^ 2 - r₁ * q₁ * md ^ 2
        let Dy := q₂ * md * D
        let Yn := -(q₂ * mn * (Xn - p₁ * s₁ * md ^ 2) + p₂ * md * D) -
          mpC W.a₁ * q₂ * md * Xn - mpC W.a₃ * Dy
        have hDG : evG D ≠ 0 := by
          dsimp only [evG]; simp only [D, md, map_mul, map_pow]
          exact mul_ne_zero (mul_ne_zero hq₁G hs₁G)
            (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hq₂G hs₂G) hdxG))
        have hDyG : evG Dy ≠ 0 := by
          dsimp only [evG]; simp only [Dy, md, map_mul]
          exact mul_ne_zero (mul_ne_zero hq₂G (mul_ne_zero (mul_ne_zero hq₂G hs₂G) hdxG)) hDG
        refine Or.inr ⟨Xn, D, Yn, Dy,
          ⟨Lg, inferInstance, inferInstance, ptG 0, ptG 1, hnsG, hDG, hDyG⟩,
          fun L _ _ x y h hDL _ => ?_⟩
        let ev : MvPolynomial (Fin 2) K → L :=
          fun P => mpE ![x, y] (mpM (algebraMap K L) P)
        have hfacD : ev D = ev q₁ * ev s₁ * (ev q₂ * ev s₂ * ev dx) ^ 2 := by simp [ev, D, md]
        have hq₁L : ev q₁ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
        have hs₁L : ev s₁ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
        have hq₂L : ev q₂ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
        have hs₂L : ev s₂ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
        have hdxL : ev dx ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
        have hmdL : ev md ≠ 0 := by
          simp only [ev, md, map_mul]
          exact mul_ne_zero (mul_ne_zero hq₂L hs₂L) hdxL
        obtain ⟨h₁, he₁⟩ := hratα L x y h hq₁L hq₂L
        obtain ⟨h₂, he₂⟩ := hratβ L x y h hs₁L hs₂L
        have hx_ne : ev p₁ / ev q₁ ≠ ev r₁ / ev s₁ := fun hk => hdxL <| by
          have := (div_eq_div_iff hq₁L hs₁L).mp hk
          change ev (r₁ * q₁ - p₁ * s₁) = 0
          simp only [ev, map_sub, map_mul]; linear_combination -this
        have hsl : (W.toAffine.baseChange L).slope (ev p₁ / ev q₁) (ev r₁ / ev s₁)
            (ev p₂ / ev q₂) (ev r₂ / ev s₂) = ev mn / ev md := by
          rw [Affine.slope_of_X_ne hx_ne]
          have hmn_e : ev mn = (ev r₂ * ev q₂ - ev p₂ * ev s₂) * ev q₁ * ev s₁ := by
            simp [ev, mn]
          have hmd_e : ev md = ev q₂ * ev s₂ * (ev r₁ * ev q₁ - ev p₁ * ev s₁) := by
            simp [ev, md, dx]
          have hdx_e : ev r₁ * ev q₁ - ev p₁ * ev s₁ ≠ 0 := by simpa [ev, dx] using hdxL
          have hsub_ne : ev p₁ / ev q₁ - ev r₁ / ev s₁ ≠ 0 := sub_ne_zero.mpr hx_ne
          rw [hmn_e, hmd_e, div_eq_div_iff hsub_ne (mul_ne_zero (mul_ne_zero hq₂L hs₂L) hdx_e)]
          field_simp [hq₁L, hq₂L, hs₁L, hs₂L]; ring
        have hba1 : (W.toAffine.baseChange L).a₁ = algebraMap K L W.a₁ := rfl
        have hba2 : (W.toAffine.baseChange L).a₂ = algebraMap K L W.a₂ := rfl
        have hba3 : (W.toAffine.baseChange L).a₃ = algebraMap K L W.a₃ := rfl
        have hax : (W.toAffine.baseChange L).addX (ev p₁ / ev q₁) (ev r₁ / ev s₁)
            (ev mn / ev md) = ev Xn / ev D := by
          simp only [Affine.addX, hba1, hba2]
          have hXn : ev Xn = ev q₁ * ev s₁ * ev mn ^ 2 + algebraMap K L W.a₁ * ev q₁ * ev s₁ *
              ev mn * ev md - algebraMap K L W.a₂ * ev D - ev p₁ * ev s₁ * ev md ^ 2 -
              ev r₁ * ev q₁ * ev md ^ 2 := by simp [ev, Xn]
          have hDe : ev D = ev q₁ * ev s₁ * ev md ^ 2 := by simp [ev, D]
          rw [hXn, hDe]; field_simp [hq₁L, hs₁L, hmdL]
        have hay : (W.toAffine.baseChange L).addY (ev p₁ / ev q₁) (ev r₁ / ev s₁)
            (ev p₂ / ev q₂) (ev mn / ev md) = ev Yn / ev Dy := by
          simp only [Affine.addY, Affine.negAddY,
            Affine.negY, hax, hba1, hba3]
          have hYn : ev Yn = -(ev q₂ * ev mn * (ev Xn - ev p₁ * ev s₁ * ev md ^ 2) +
              ev p₂ * ev md * ev D) - algebraMap K L W.a₁ * ev q₂ * ev md * ev Xn -
              algebraMap K L W.a₃ * ev Dy := by simp [ev, Yn]
          have hDye : ev Dy = ev q₂ * ev md * ev D := by simp [ev, Dy]
          have hDe : ev D = ev q₁ * ev s₁ * ev md ^ 2 := by simp [ev, D]
          have hDL' : ev q₁ * ev s₁ * ev md ^ 2 ≠ 0 := hDe ▸ hDL
          rw [hYn, hDye, hDe]; field_simp [hq₁L, hq₂L, hs₁L, hmdL, hDL']
        have hns3 : (W.toAffine.baseChange L).Nonsingular (ev Xn / ev D) (ev Yn / ev Dy) := by
          have hn := Affine.nonsingular_add h₁ h₂ (fun hk => hx_ne hk.1)
          rwa [hsl, hax, hay] at hn
        have hadd := Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx_ne
        refine ⟨hns3, ?_⟩
        simp only [AddMonoidHom.add_apply, he₁, he₂]
        exact hadd.trans (by rw [Point.some.injEq, hsl]; exact ⟨hax, hay⟩)
      · push Not at hdxG
        let dy : MvPolynomial (Fin 2) K := p₂ * q₁ * s₂ + r₂ * q₁ * q₂ +
          mpC W.a₁ * p₁ * q₂ * s₂ + mpC W.a₃ * q₁ * q₂ * s₂
        by_cases hdyG : evG dy ≠ 0
        · let mn := (3 * p₁ ^ 2 * q₂ + 2 * mpC W.a₂ * p₁ * q₁ * q₂ +
            mpC W.a₄ * q₁ ^ 2 * q₂ - mpC W.a₁ * p₂ * q₁ ^ 2) * s₂
          let md := q₁ * dy
          let D := q₁ * md ^ 2 * s₁ * s₂
          let Xn := (q₁ * mn ^ 2 + mpC W.a₁ * q₁ * mn * md -
            mpC W.a₂ * q₁ * md ^ 2 - 2 * p₁ * md ^ 2) * s₁ * s₂
          let Dy := q₂ * md * D
          let Yn := -(q₂ * mn * (Xn - p₁ * md ^ 2 * s₁ * s₂) + p₂ * md * D) -
            mpC W.a₁ * q₂ * md * Xn - mpC W.a₃ * Dy
          have hDG : evG D ≠ 0 := by
            dsimp only [evG]; simp only [D, md, map_mul, map_pow]
            exact mul_ne_zero
              (mul_ne_zero (mul_ne_zero hq₁G (pow_ne_zero 2 (mul_ne_zero hq₁G hdyG))) hs₁G) hs₂G
          have hDyG : evG Dy ≠ 0 := by
            dsimp only [evG]; simp only [Dy, md, map_mul]
            exact mul_ne_zero (mul_ne_zero hq₂G (mul_ne_zero hq₁G hdyG)) hDG
          refine Or.inr ⟨Xn, D, Yn, Dy,
            ⟨Lg, inferInstance, inferInstance, ptG 0, ptG 1, hnsG, hDG, hDyG⟩,
            fun L _ _ x y h hDL hDyL => ?_⟩
          let ev : MvPolynomial (Fin 2) K → L :=
            fun P => mpE ![x, y] (mpM (algebraMap K L) P)
          have hfacD : ev D = ev q₁ * (ev q₁ * ev dy) ^ 2 * ev s₁ * ev s₂ := by simp [ev, D, md]
          have hfacDy : ev Dy = ev q₂ * (ev q₁ * ev dy) * ev D := by simp [ev, Dy, md]
          have hq₁L : ev q₁ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
          have hs₁L : ev s₁ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
          have hs₂L : ev s₂ ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
          have hdyL : ev dy ≠ 0 := fun hk => hDL (by change ev _ = 0; rw [hfacD, hk]; ring)
          have hq₂L : ev q₂ ≠ 0 := fun hk => hDyL (by change ev _ = 0; rw [hfacDy, hk]; ring)
          have hdxL : ev dx = 0 := by by_contra hne; exact (eval_genPt_ne_zero W h.left hne) hdxG
          have hx_eq : ev p₁ / ev q₁ = ev r₁ / ev s₁ := by
            rw [div_eq_div_iff hq₁L hs₁L]
            have : ev r₁ * ev q₁ - ev p₁ * ev s₁ = 0 := by simpa [ev, dx] using hdxL
            linear_combination -this
          obtain ⟨h₁, he₁⟩ := hratα L x y h hq₁L hq₂L
          obtain ⟨h₂, he₂⟩ := hratβ L x y h hs₁L hs₂L
          have hy_ne : ev p₂ / ev q₂ ≠
              (W.toAffine.baseChange L).negY (ev r₁ / ev s₁) (ev r₂ / ev s₂) := fun hk => hdyL <| by
            rw [← hx_eq] at hk
            have hdy_e : ev dy = ev p₂ * ev q₁ * ev s₂ + ev r₂ * ev q₁ * ev q₂ +
                algebraMap K L W.a₁ * ev p₁ * ev q₂ * ev s₂ +
                algebraMap K L W.a₃ * ev q₁ * ev q₂ * ev s₂ := by simp [ev, dy]
            rw [hdy_e]
            have hk' : ev p₂ / ev q₂ = -(ev r₂ / ev s₂) -
                algebraMap K L W.a₁ * (ev p₁ / ev q₁) - algebraMap K L W.a₃ := hk
            field_simp [hq₁L, hq₂L, hs₂L] at hk'; linear_combination hk'
          have hmdL : ev md ≠ 0 := by
            simp only [ev, md, map_mul]
            exact mul_ne_zero hq₁L hdyL
          have hba1 : (W.toAffine.baseChange L).a₁ = algebraMap K L W.a₁ := rfl
          have hba2 : (W.toAffine.baseChange L).a₂ = algebraMap K L W.a₂ := rfl
          have hba3 : (W.toAffine.baseChange L).a₃ = algebraMap K L W.a₃ := rfl
          have hba4 : (W.toAffine.baseChange L).a₄ = algebraMap K L W.a₄ := rfl
          have hy_eq12 : ev p₂ / ev q₂ = ev r₂ / ev s₂ := by
            have e1 := (Affine.equation_iff _ _).mp h₁.left
            have e2 := (Affine.equation_iff _ _).mp h₂.left
            rw [← hx_eq] at e2
            have hfac : (ev p₂ / ev q₂ - ev r₂ / ev s₂) *
                (ev p₂ / ev q₂ - (-(ev r₂ / ev s₂) - (W.toAffine.baseChange L).a₁ *
                  (ev p₁ / ev q₁) - (W.toAffine.baseChange L).a₃)) = 0 := by
              linear_combination e1 - e2
            refine sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right fun hk => hy_ne ?_)
            rw [← hx_eq]; exact sub_eq_zero.mp hk
          have hsl : (W.toAffine.baseChange L).slope (ev p₁ / ev q₁) (ev r₁ / ev s₁)
              (ev p₂ / ev q₂) (ev r₂ / ev s₂) = ev mn / ev md := by
            rw [Affine.slope_of_Y_ne hx_eq hy_ne]
            have hsub : ev p₂ / ev q₂ -
                (W.toAffine.baseChange L).negY (ev p₁ / ev q₁) (ev p₂ / ev q₂) =
                ev dy / (ev q₁ * ev q₂ * ev s₂) := by
              nth_rw 2 [hy_eq12]
              simp only [Affine.negY, hba1, hba3]
              have hdy_e : ev dy = ev p₂ * ev q₁ * ev s₂ + ev r₂ * ev q₁ * ev q₂ +
                  algebraMap K L W.a₁ * ev p₁ * ev q₂ * ev s₂ +
                  algebraMap K L W.a₃ * ev q₁ * ev q₂ * ev s₂ := by simp [ev, dy]
              rw [hdy_e]; field_simp [hq₁L, hq₂L, hs₂L]; ring
            rw [hsub, hba1, hba2, hba4]
            have hmn_e : ev mn = (3 * ev p₁ ^ 2 * ev q₂ +
                2 * algebraMap K L W.a₂ * ev p₁ * ev q₁ * ev q₂ +
                algebraMap K L W.a₄ * ev q₁ ^ 2 * ev q₂ -
                algebraMap K L W.a₁ * ev p₂ * ev q₁ ^ 2) * ev s₂ := by simp [ev, mn]
            have hmd_e : ev md = ev q₁ * ev dy := by simp [ev, md]
            rw [hmn_e, hmd_e]; field_simp [hq₁L, hq₂L, hs₂L, hdyL]
          have hax : (W.toAffine.baseChange L).addX (ev p₁ / ev q₁) (ev r₁ / ev s₁)
              (ev mn / ev md) = ev Xn / ev D := by
            rw [← hx_eq]; simp only [Affine.addX, hba1, hba2]
            have hXn : ev Xn = (ev q₁ * ev mn ^ 2 + algebraMap K L W.a₁ * ev q₁ * ev mn * ev md -
                algebraMap K L W.a₂ * ev q₁ * ev md ^ 2 - 2 * ev p₁ * ev md ^ 2) *
                ev s₁ * ev s₂ := by simp [ev, Xn]
            have hDe : ev D = ev q₁ * ev md ^ 2 * ev s₁ * ev s₂ := by simp [ev, D]
            rw [hXn, hDe]; field_simp [hq₁L, hmdL, hs₁L, hs₂L]; ring
          have hay : (W.toAffine.baseChange L).addY (ev p₁ / ev q₁) (ev r₁ / ev s₁)
              (ev p₂ / ev q₂) (ev mn / ev md) = ev Yn / ev Dy := by
            simp only [Affine.addY, Affine.negAddY,
              Affine.negY, hax, hba1, hba3]
            have hYn : ev Yn = -(ev q₂ * ev mn * (ev Xn - ev p₁ * ev md ^ 2 * ev s₁ * ev s₂) +
                ev p₂ * ev md * ev D) - algebraMap K L W.a₁ * ev q₂ * ev md * ev Xn -
                algebraMap K L W.a₃ * ev Dy := by simp [ev, Yn]
            have hDye : ev Dy = ev q₂ * ev md * ev D := by simp [ev, Dy]
            have hDe : ev D = ev q₁ * ev md ^ 2 * ev s₁ * ev s₂ := by simp [ev, D]
            have hDL' : ev q₁ * ev md ^ 2 * ev s₁ * ev s₂ ≠ 0 := hDe ▸ hDL
            rw [hYn, hDye, hDe]; field_simp [hq₁L, hq₂L, hs₁L, hs₂L, hmdL, hDL']
          have hns3 : (W.toAffine.baseChange L).Nonsingular (ev Xn / ev D) (ev Yn / ev Dy) := by
            have hn := Affine.nonsingular_add h₁ h₂ (fun hk => hy_ne hk.2)
            rwa [hsl, hax, hay] at hn
          refine ⟨hns3, ?_⟩
          simp only [AddMonoidHom.add_apply, he₁, he₂]
          rw [pt_add_of_Y_ne h₁ h₂ hx_eq hy_ne, Point.some.injEq, hsl]
          exact ⟨hax, hay⟩
        · push Not at hdyG
          refine Or.inl (eq_zero_of_open_vanish W hW (fun L _ _ => α L + β L) hnat B hBG ?_)
          intro L _ _ x y h hBL
          let ev : MvPolynomial (Fin 2) K → L :=
            fun P => mpE ![x, y] (mpM (algebraMap K L) P)
          have hfB : ev B = ev q₁ * ev q₂ * ev s₁ * ev s₂ := by simp [ev, B]
          have hq₁L : ev q₁ ≠ 0 := fun hk => hBL (by change ev _ = 0; rw [hfB, hk]; ring)
          have hq₂L : ev q₂ ≠ 0 := fun hk => hBL (by change ev _ = 0; rw [hfB, hk]; ring)
          have hs₁L : ev s₁ ≠ 0 := fun hk => hBL (by change ev _ = 0; rw [hfB, hk]; ring)
          have hs₂L : ev s₂ ≠ 0 := fun hk => hBL (by change ev _ = 0; rw [hfB, hk]; ring)
          have hdxL : ev dx = 0 := by by_contra hne; exact (eval_genPt_ne_zero W h.left hne) hdxG
          have hdyL : ev dy = 0 := by by_contra hne; exact (eval_genPt_ne_zero W h.left hne) hdyG
          have hx_eq : ev p₁ / ev q₁ = ev r₁ / ev s₁ := by
            rw [div_eq_div_iff hq₁L hs₁L]
            have : ev r₁ * ev q₁ - ev p₁ * ev s₁ = 0 := by simpa [ev, dx] using hdxL
            linear_combination -this
          have hy_eq : ev p₂ / ev q₂ =
              (W.toAffine.baseChange L).negY (ev r₁ / ev s₁) (ev r₂ / ev s₂) := by
            rw [← hx_eq]
            have : ev p₂ * ev q₁ * ev s₂ + ev r₂ * ev q₁ * ev q₂ +
                algebraMap K L W.a₁ * ev p₁ * ev q₂ * ev s₂ +
                algebraMap K L W.a₃ * ev q₁ * ev q₂ * ev s₂ = 0 := by simpa [ev, dy] using hdyL
            change ev p₂ / ev q₂ = -(ev r₂ / ev s₂) -
              algebraMap K L W.a₁ * (ev p₁ / ev q₁) - algebraMap K L W.a₃
            field_simp [hq₁L, hq₂L, hs₂L]; linear_combination this
          obtain ⟨h₁, he₁⟩ := hratα L x y h hq₁L hq₂L
          obtain ⟨h₂, he₂⟩ := hratβ L x y h hs₁L hs₂L
          simp only [AddMonoidHom.add_apply, he₁, he₂]
          exact Point.add_of_Y_eq hx_eq hy_eq

private lemma ee_id {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) :
    IsEllipticEnd W (fun _ _ _ => AddMonoidHom.id _) := by
  let Lg : Type := FractionRing (PowerSeries K)
  have hnsG : (W.toAffine.baseChange Lg).Nonsingular
      (algebraMap (PowerSeries K) Lg pX / algebraMap (PowerSeries K) Lg (wW W))
      (-1 / algebraMap (PowerSeries K) Lg (wW W)) :=
    genPt_ns W hW
  refine ⟨fun _ _ _ _ _ _ _ _ => rfl,
    Or.inr ⟨mpX 0, 1, mpX 1, 1,
      ⟨Lg, inferInstance, inferInstance, _, _, hnsG, by simp, by simp⟩,
      fun L _ _ x y h _ _ => ⟨by simpa using h, by simp⟩⟩⟩

private lemma ee_zsm {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) (n : ℤ)
    {α : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point}
    (hα : IsEllipticEnd W α) :
    IsEllipticEnd W (fun L _ _ => n • α L) := by
  have hnat : ∀ k : ℕ, IsEllipticEnd W (fun L _ _ => (k : ℕ) • α L) := fun k => by
    induction k with
    | zero => exact ⟨fun _ _ _ _ _ _ _ _ => by simp, Or.inl fun _ _ _ _ => by simp⟩
    | succ m ih => simpa only [succ_nsmul] using ee_add W hW ih hα
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hnat k
  | negSucc k => simpa only [negSucc_zsmul] using ee_neg W (hnat (k + 1))

private lemma x_cc0 {K : Type*} [Field K] : mCC (pX : PowerSeries K) = 0 := pCCX

private lemma ee_eq0_gen {K : Type} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) (φ : EllipticEnd W)
    (h0 : φ.1 (FractionRing (PowerSeries K))
      (fPt W hW x_cc0 PowerSeries.X_ne_zero) = 0) :
    ∀ (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point), φ.1 L P = 0 := by
  rcases φ.2.2 with hall | ⟨p₁, q₁, p₂, q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁, hq₂⟩, hrat⟩
  · exact hall
  · exfalso
    let _ := fL₀; let _ := aL₀
    obtain ⟨_, heq⟩ := hrat (FractionRing (PowerSeries K)) _ _
      (genPt_ns W hW)
      (eval_genPt_ne_zero W hns₀.left hq₁) (eval_genPt_ne_zero W hns₀.left hq₂)
    have h0' : φ.1 (FractionRing (PowerSeries K))
        (Point.some _ _ (genPt_ns W hW)) = 0 := by
      simpa only [fPt, ps_subst_X_self] using h0
    exact nomatch (h0'.symm.trans heq)

private lemma fgl_a0R {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) {a : PowerSeries K} (ha : pCC a = 0) :
    mSb ![a, 0] (FGL W) = a := by
  have h1 := congr_arg (pSb a)
    (fgl_sub_r0 W (by
      have hz0' : mCC (pX : PowerSeries K) = 0 :=
        pCCX
      obtain ⟨hi0, hi_ne, hn1⟩ := formalPt_neg W hW hz0' PowerSeries.X_ne_zero
      obtain ⟨hii0, hii_ne, hn2⟩ := formalPt_neg W hW hi0 hi_ne
      have heq := formalPt_eq_of_x_div_y W hW hii0 hii_ne hz0' PowerSeries.X_ne_zero
        (by rw [← hn2, ← hn1, neg_neg])
      rwa [ps_subst_X_self] at heq))
  rw [PowerSeries.subst_X (hasSubst_of_cc ha)] at h1
  refine (?_ : _ = pSb a
    (mSb ![pX, 0] (FGL W))).trans h1
  symm; change mSb (fun _ : Unit => a) _ = _
  rw [MvPowerSeries.subst_comp_subst_apply
    (mhs_pair pCCX (map_zero _))
    (PowerSeries.HasSubst.const (hasSubst_of_cc ha))]
  congr 1; funext i; fin_cases i
  · exact PowerSeries.subst_X (hasSubst_of_cc ha)
  · change mSb (fun _ : Unit => a) (0 : PowerSeries K) = 0
    rw [← MvPowerSeries.coe_substAlgHom (PowerSeries.HasSubst.const (hasSubst_of_cc ha)), map_zero]

private lemma fgl_a0L {K : Type*} [Field K] (W : WeierstrassCurve K)
    (hW : W.IsElliptic) {a : PowerSeries K} (ha : pCC a = 0) :
    mSb ![0, a] (FGL W) = a := by
  refine (?_ : _ = mSb ![a, 0] (FGL W)).trans
    (fgl_a0R W hW ha)
  refine (congr_arg (mSb ![(0 : PowerSeries K), a])
    (fgl_comm W hW)).symm.trans ?_
  rw [MvPowerSeries.subst_comp_subst_apply
    (mhs_pair (by simp) (by simp)) (mhs_pair (map_zero _) ha)]
  congr 1; funext i; fin_cases i <;>
    simp [MvPowerSeries.subst_X (mhs_pair (map_zero _) ha)]

private lemma zsmul_end_genPt {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (n : ℤ) (θ : EllipticEnd W) :
    let G := fPt W hW x_cc0 PowerSeries.X_ne_zero
    ∃ g : PowerSeries K, IsFormalGroupEnd (FGL W) g ∧
      pCf 1 g = (n : K) * eSl W hW θ ∧
      (g = 0 → n • θ.1 (FractionRing (PowerSeries K)) G = 0) ∧
      (∀ (h0 : mCC g = 0) (hg : g ≠ 0),
        n • θ.1 (FractionRing (PowerSeries K)) G = fPt W hW h0 hg) := by
  let Lg := FractionRing (PowerSeries K)
  let G := fPt W hW x_cc0 PowerSeries.X_ne_zero
  obtain ⟨f, hf⟩ := ex_ifs W hW θ
  have hn_spec := iFE_spec W hW n
  let g : PowerSeries K := pSb f (iFE W n)
  have hg_end : IsFormalGroupEnd (FGL W) g :=
    fge_comp (cc_fgl W) (cc_fgl W)
      hf.1.1 hn_spec.1.1 hf.1.2 hn_spec.1.2
  have hg_c1 : pCf 1 g = (n : K) * eSl W hW θ := by
    rw [cf1_sub hf.1.1, hn_spec.2, esl_of_ind W hW hf]
  refine ⟨g, hg_end, hg_c1, ?_, ?_⟩
  · intro hg0
    by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hf0 : f = 0
      · rw [ifs_eq0 W hW (hf0 ▸ hf) Lg G, smul_zero]
      · exact (hn0 (by simpa [subst_one_eq_zero hf.1.1 hf0 hg0] using hn_spec.2.symm)).elim
  · intro _ hg_ne
    have hn0 : n ≠ 0 := fun hk => hg_ne <| by
      have : iFE W 0 = 0 := rfl
      simp [g, hk, this, ← PowerSeries.coe_substAlgHom (hasSubst_of_cc hf.1.1)]
    have hf_ne : f ≠ 0 := fun hk => hg_ne <|
      fge_eq_cf1 W hg_end (fge_zero W hW)
        (by rw [cf1_sub hf.1.1, hk, map_zero, mul_zero])
    rw [ifs_fpt W hW hf hf_ne]
    have hz := zsmul_formalPt W hW n hf.1.1 hf_ne
    rw [dif_neg hn0] at hz; exact hz

private lemma endSlope_id {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) :
    eSl W hW ⟨fun _ _ _ => AddMonoidHom.id _, ee_id W hW⟩ = 1 := by
  have hw_ne : algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (wW W) ≠ 0 :=
    mt (fun h => frInj (PowerSeries K) _ (h.trans (map_zero _).symm)) (wW_ne0 W)
  have hy_ne : (-1 : FractionRing (PowerSeries K)) / algebraMap _ _ (wW W) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw_ne
  refine (esl_of_ind W hW (f := pX) ?_).trans PowerSeries.coeff_one_X
  exact ⟨fge_id W, Or.inr ⟨genPt_ns W hW, _, _, genPt_ns W hW, rfl, hy_ne,
    by rw [eq_div_iff hy_ne]; ring⟩⟩

private lemma end_linear_rel_genPt {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    (φ ψ : EllipticEnd W) (m u v : ℤ)
    (hslope : (m : K) * eSl W hW φ = (u : K) + (v : K) * eSl W hW ψ) :
    let G := fPt W hW x_cc0 PowerSeries.X_ne_zero
    m • φ.1 (FractionRing (PowerSeries K)) G =
      u • G + v • ψ.1 (FractionRing (PowerSeries K)) G := by
  let Lg := FractionRing (PowerSeries K)
  let G : (W.toAffine.baseChange Lg).Point :=
    fPt W hW x_cc0 PowerSeries.X_ne_zero
  let idE : EllipticEnd W := ⟨fun _ _ _ => AddMonoidHom.id _, ee_id W hW⟩
  obtain ⟨g₁, hg₁, hc₁, hz₁, hnz₁'⟩ := zsmul_end_genPt W hW m φ
  obtain ⟨g₂, hg₂, hc₂, hz₂, hnz₂'⟩ := zsmul_end_genPt W hW u idE
  obtain ⟨g₃, hg₃, hc₃, hz₃, hnz₃'⟩ := zsmul_end_genPt W hW v ψ
  rw [endSlope_id W hW, mul_one] at hc₂
  obtain ⟨hg23, hc23⟩ := fge_fadd W hW hg₂ hg₃
  have hg_eq : g₁ = mSb ![g₂, g₃] (FGL W) :=
    fge_eq_cf1 W hg₁ hg23 (by rw [hc₁, hc23, hc₂, hc₃, hslope])
  have hfe : ∀ {a b : PowerSeries K} (ha : mCC a = 0) (ha' : a ≠ 0)
      (hb : mCC b = 0) (hb' : b ≠ 0), a = b → fPt W hW ha ha' = fPt W hW hb hb' := by
    rintro a _ _ _ _ _ rfl; rfl
  have ha2 : ∀ {a b c d : (W.toAffine.baseChange Lg).Point},
      a = b → c = d → a + c = b + d := by rintro _ _ _ _ rfl rfl; rfl
  have hRHS : (mSb ![g₂, g₃] (FGL W) = 0 → u • G + v • ψ.1 Lg G = 0) ∧
      (∀ hne : mSb ![g₂, g₃] (FGL W) ≠ 0, u • G + v • ψ.1 Lg G = fPt W hW hg23.1 hne) := by
    by_cases h2 : g₂ = 0
    · have e : mSb ![g₂, g₃] (FGL W) = g₃ := h2 ▸ fgl_a0L W hW hg₃.1
      exact ⟨fun h0 => (ha2 (hz₂ h2) (hz₃ (e ▸ h0))).trans (zero_add 0),
        fun hne => (ha2 (hz₂ h2) (hnz₃' hg₃.1 (e ▸ hne))).trans
          ((zero_add _).trans (hfe _ _ _ _ e.symm))⟩
    · by_cases h3 : g₃ = 0
      · have e : mSb ![g₂, g₃] (FGL W) = g₂ := h3 ▸ fgl_a0R W hW hg₂.1
        exact ⟨fun h0 => (ha2 (hz₂ (e ▸ h0)) (hz₃ h3)).trans (add_zero 0),
          fun hne => (ha2 (hnz₂' hg₂.1 (e ▸ hne)) (hz₃ h3)).trans
            ((add_zero _).trans (hfe _ _ _ _ e.symm))⟩
      · have hadd := fPt_add_ps W hW hg₂.1 h2 hg₃.1 h3
        dsimp only at hadd
        exact ⟨fun h0 => (ha2 (hnz₂' hg₂.1 h2) (hnz₃' hg₃.1 h3)).trans
            (by rw [dif_pos h0] at hadd; exact hadd),
          fun hne => (ha2 (hnz₂' hg₂.1 h2) (hnz₃' hg₃.1 h3)).trans
            (by rw [dif_neg hne] at hadd; exact hadd)⟩
  by_cases h1 : g₁ = 0
  · exact (hz₁ h1).trans (hRHS.1 (hg_eq ▸ h1)).symm
  · exact (hnz₁' hg₁.1 h1).trans ((hfe _ _ _ _ hg_eq).trans (hRHS.2 (hg_eq ▸ h1)).symm)

private noncomputable def mkLC {K : Type} [Field K] {W : WeierstrassCurve K}
    (φ ψ : EllipticEnd W) (m u v : ℤ) (M : Type) [Field M] [Algebra K M] :
    (W.toAffine.baseChange M).Point →+ (W.toAffine.baseChange M).Point :=
  m • φ.1 M + (-(u • AddMonoidHom.id _) + -(v • ψ.1 M))

private lemma mkLC_apply {K : Type} [Field K] {W : WeierstrassCurve K}
    (φ ψ : EllipticEnd W) (m u v : ℤ) (L : Type) [Field L] [Algebra K L]
    (x : (W.toAffine.baseChange L).Point) :
    mkLC φ ψ m u v L x = m • φ.1 L x + (-(u • x) + -(v • ψ.1 L x)) := rfl

private lemma linCombEnd {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic) (φ ψ : EllipticEnd W) (m u v : ℤ) :
    IsEllipticEnd W (mkLC φ ψ m u v) :=
  ee_add W hW (ee_zsm W hW m φ.2)
    (ee_add W hW
      (ee_neg W (ee_zsm W hW u (ee_id W hW)))
      (ee_neg W (ee_zsm W hW v ψ.2)))

private lemma pt_neg_add_zero {A : Type*} [AddCommGroup A] {a b c : A} (h : a = b + c) :
    a + (-b + -c) = 0 := by
  rw [h, add_comm (-b) (-c), ← neg_add_rev, add_neg_cancel]

private lemma pt_eq_of_neg_add_zero {A : Type*} [AddCommGroup A] {a b c : A}
    (h : a + (-b + -c) = 0) : a = b + c := by
  rw [add_comm (-b) (-c), ← neg_add_rev, ← sub_eq_add_neg] at h; exact eq_of_sub_eq_zero h

private lemma mkLC_zero {K : Type} [Field K] {W : WeierstrassCurve K}
    (φ ψ : EllipticEnd W) (m u v : ℤ) (L : Type) [Field L] [Algebra K L]
    (x : (W.toAffine.baseChange L).Point) {d : DecidableEq L}
    (h : @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) m (φ.1 L x) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ _ d).toAdd)
        (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) u x)
        (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) v (ψ.1 L x))) :
    mkLC φ ψ m u v L x = 0 := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  exact (mkLC_apply φ ψ m u v L x).trans (pt_neg_add_zero h)

private lemma eq_of_mkLC_zero {K : Type} [Field K] {W : WeierstrassCurve K}
    (φ ψ : EllipticEnd W) (m u v : ℤ) (L : Type) [Field L] [Algebra K L]
    (x : (W.toAffine.baseChange L).Point) (d : DecidableEq L)
    (h : mkLC φ ψ m u v L x = 0) :
    @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) m (φ.1 L x) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (@Point.instAddZeroClass L _ _ d).toAdd)
        (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) u x)
        (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@Point.instAddCommGroup L _ _ d).toZSMul.toSMul) v (ψ.1 L x)) := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  exact pt_eq_of_neg_add_zero ((mkLC_apply φ ψ m u v L x).symm.trans h)

private theorem end_linear_rel {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (hW : W.IsElliptic)
    (φ ψ : EllipticEnd W) (m u v : ℤ)
    (hslope : (m : K) * eSl W hW φ = (u : K) + (v : K) * eSl W hW ψ)
    (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point) :
    m • φ.1 L P = u • P + v • ψ.1 L P :=
  eq_of_mkLC_zero φ ψ m u v L P _ <|
    ee_eq0_gen W hW ⟨_, linCombEnd W hW φ ψ m u v⟩
      (mkLC_zero φ ψ m u v _ _ (end_linear_rel_genPt W hW φ ψ m u v hslope)) L P

private lemma mvPoly_rat_subst {K : Type*} [Field K]
    (a₁ b₁ a₂ b₂ : MvPolynomial (Fin 2) K) (q : MvPolynomial (Fin 2) K) :
    ∃ (N : ℕ) (Q : MvPolynomial (Fin 2) K),
      ∀ (L : Type*) [Field L] [Algebra K L] (x y : L),
        let ev := fun P : MvPolynomial (Fin 2) K =>
          mpE ![x, y] (mpM (algebraMap K L) P)
        ev b₁ ≠ 0 → ev b₂ ≠ 0 →
        (ev b₁ * ev b₂) ^ N *
          mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
            (mpM (algebraMap K L) q) = ev Q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0, mpC c, fun L _ _ x y _ _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨N₁, Q₁, h₁⟩ := hp; obtain ⟨N₂, Q₂, h₂⟩ := hr
    refine ⟨N₁ + N₂, (b₁ * b₂) ^ N₂ * Q₁ + (b₁ * b₂) ^ N₁ * Q₂,
      fun L _ _ x y hb₁ hb₂ => ?_⟩
    have e1 := h₁ L x y hb₁ hb₂; have e2 := h₂ L x y hb₁ hb₂
    dsimp only at e1 e2 ⊢
    simp only [map_add, map_mul, map_pow]
    rw [← e1, ← e2, pow_add]; ring
  | mul_X p i hp =>
    obtain ⟨N, Q, hQ⟩ := hp
    fin_cases i
    · refine ⟨N + 1, Q * a₁ * b₂, fun L _ _ x y hb₁ hb₂ => ?_⟩
      have e := hQ L x y hb₁ hb₂
      dsimp only at e ⊢
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
      have hv0 : (![mpE ![x, y] (mpM (algebraMap K L) a₁) /
          mpE ![x, y] (mpM (algebraMap K L) b₁),
        mpE ![x, y] (mpM (algebraMap K L) a₂) /
          mpE ![x, y] (mpM (algebraMap K L) b₂)] : Fin 2 → L)
        ((fun j => j) ⟨0, by omega⟩) =
        mpE ![x, y] (mpM (algebraMap K L) a₁) /
          mpE ![x, y] (mpM (algebraMap K L) b₁) := rfl
      rw [hv0, pow_succ, show ∀ X Y Z W V : L, X * (Y * Z) * (W * (V / Y)) =
        (X * W) * (Y * (V / Y)) * Z from fun _ _ _ _ _ => by ring,
        e, mul_div_cancel₀ _ hb₁]
    · refine ⟨N + 1, Q * a₂ * b₁, fun L _ _ x y hb₁ hb₂ => ?_⟩
      have e := hQ L x y hb₁ hb₂
      dsimp only at e ⊢
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
      have hv1 : (![mpE ![x, y] (mpM (algebraMap K L) a₁) /
          mpE ![x, y] (mpM (algebraMap K L) b₁),
        mpE ![x, y] (mpM (algebraMap K L) a₂) /
          mpE ![x, y] (mpM (algebraMap K L) b₂)] : Fin 2 → L)
        ((fun j => j) ⟨1, by omega⟩) =
        mpE ![x, y] (mpM (algebraMap K L) a₂) /
          mpE ![x, y] (mpM (algebraMap K L) b₂) := rfl
      rw [hv1, pow_succ, show ∀ X Y Z W V : L, X * (Y * Z) * (W * (V / Z)) =
        (X * W) * (Z * (V / Z)) * Y from fun _ _ _ _ _ => by ring,
        e, mul_div_cancel₀ _ hb₂]

private noncomputable def negCmIEnd : EllipticEnd curveE0 :=
  ⟨fun L _ _ => -cmIMap L, ee_neg curveE0 cmIEnd.2⟩

private lemma endSlope_negCmIEnd :
    eSl curveE0 isElliptic_E0 negCmIEnd = iG := by
  let f : PowerSeries QGauss := pC iG * pX
  have hf0 : mCC f = 0 := by change pCC f = 0; simp [f]
  have hi_ne : iG ≠ 0 := fun hk => by have := congr_arg QGauss.im hk; simp [iG] at this
  have hf_ne : f ≠ 0 := fun hk => hi_ne (by simpa [f] using congr_arg (pCf 1) hk)
  have hwf : pSb f (wW curveE0) =
      pC (-iG) * wW curveE0 := by
    have hci : (pC iG : PowerSeries QGauss) ^ 2 = -1 := by
      rw [← map_pow, iG_sq, map_neg, map_one]
    have hci3 : (pC iG : PowerSeries QGauss) ^ 3 = pC (-iG) := by
      rw [pow_succ, hci, map_neg]; ring
    have hci4 : (pC (-iG) : PowerSeries QGauss) * pC iG = 1 := by
      rw [← map_mul, neg_mul, ← sq, iG_sq, neg_neg, map_one]
    symm; refine weierstrassW_mv_unique curveE0 hf0
      (by change pCC _ = 0; simp [cc_wW]) ?_
    have hw := weierstrassW_eq curveE0
    have ha : curveE0.a₁ = 0 ∧ curveE0.a₂ = 0 ∧ curveE0.a₃ = 0 ∧
        curveE0.a₄ = -1 ∧ curveE0.a₆ = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, map_zero, map_neg, map_one,
      zero_mul, add_zero] at hw ⊢
    rw [show -(pC iG : PowerSeries QGauss) = pC (-iG) from (map_neg _ _).symm]
    change pC (-iG) * wW curveE0 =
      f ^ 3 + -(1 : PowerSeries QGauss) * f * (pC (-iG) * wW curveE0) ^ 2
    dsimp only [f]
    have hni2 : (pC (-iG) : PowerSeries QGauss) ^ 2 = -1 := by
      rw [map_neg, neg_sq, hci]
    calc pC (-iG) * wW curveE0
        = pC (-iG) * (pX ^ 3 -
            pX * wW curveE0 ^ 2) := by congr 1; linear_combination hw
      _ = (pC iG * pX) ^ 3 +
            -(1 : PowerSeries QGauss) * (pC iG * pX) *
            (pC (-iG) * wW curveE0) ^ 2 := by
          rw [mul_pow, hci3, mul_pow, hni2, map_neg]; ring
  have hspec := (ex_ifs curveE0 isElliptic_E0 negCmIEnd).choose_spec
  let g := (ex_ifs curveE0 isElliptic_E0 negCmIEnd).choose
  let Lg := FractionRing (PowerSeries QGauss)
  let ι := algebraMap (PowerSeries QGauss) Lg
  have hz0 : mCC (pX : PowerSeries QGauss) = 0 := pCCX
  have hz_ne : (pX : PowerSeries QGauss) ≠ 0 := PowerSeries.X_ne_zero
  have hw_ne : ι (wW curveE0) ≠ 0 :=
    mt (fun h => frInj (PowerSeries QGauss) Lg (h.trans (map_zero _).symm))
      (wW_ne0 curveE0)
  have hpt : negCmIEnd.1 Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne) =
      fPt curveE0 isElliptic_E0 hf0 hf_ne := by
    have hni_ne : algebraMap QGauss Lg (-iG) ≠ 0 := fun hk =>
      hi_ne (neg_eq_zero.mp ((algebraMap QGauss Lg).injective (hk.trans (map_zero _).symm)))
    have hC : ∀ c : QGauss, ι (pC c) = algebraMap QGauss Lg c := fun _ => rfl
    have hci : algebraMap QGauss Lg iG * algebraMap QGauss Lg (-iG) = 1 := by
      rw [← map_mul, mul_neg, ← sq, iG_sq, neg_neg, map_one]
    change -(cmIMap Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne)) = _
    dsimp only [fPt, cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Point.neg_some, Point.some.injEq]
    have hXw : pSb (pX : PowerSeries QGauss) (wW curveE0) =
        wW curveE0 := ps_subst_X_self _
    simp only [Affine.negY, hwf, hXw, map_mul,
      show (curveE0.toAffine.baseChange Lg).a₁ = 0 from map_zero _,
      show (curveE0.toAffine.baseChange Lg).a₃ = 0 from map_zero _]
    have hni_eq : algebraMap QGauss Lg (-iG) = -algebraMap QGauss Lg iG := map_neg _ _
    have hni_ne' : -algebraMap QGauss Lg iG ≠ 0 := hni_eq ▸ hni_ne
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      have hCi : ι (pC iG) = algebraMap QGauss Lg iG := rfl
      have hCni : ι (pC (-iG)) = -algebraMap QGauss Lg iG := (hC (-iG)).trans (map_neg _ _)
      rw [map_mul, hCi, hCni, ← neg_div, div_eq_div_iff hw_ne (mul_ne_zero hni_ne' hw_ne)]; ring
    · have hCni : ι (pC (-iG)) = -algebraMap QGauss Lg iG := (hC (-iG)).trans (map_neg _ _)
      rw [hCni]; rw [hni_eq] at hci
      have h1 : -(-(algebraMap QGauss Lg iG) * (-1 / ι (wW curveE0))) - 0 *
          -(ι pX / ι (wW curveE0)) - 0 =
          (-algebraMap QGauss Lg iG) / ι (wW curveE0) := by ring
      rw [h1, div_eq_div_iff hw_ne (mul_ne_zero hni_ne' hw_ne)]
      linear_combination -(ι (wW curveE0)) * hci
  have hg_ne : g ≠ 0 := fun hk => by
    have hspec' : IsInducedFormalSeries curveE0 negCmIEnd g := hspec
    have h0 := ifs_eq0 curveE0 isElliptic_E0 (hk ▸ hspec') Lg
      (fPt curveE0 isElliptic_E0 hz0 hz_ne)
    rw [hpt] at h0; exact nomatch h0
  have hgf : g = f := formalPt_eq_of_x_div_y curveE0 isElliptic_E0 hspec.1.1 hg_ne hf0 hf_ne
    ((ifs_fpt curveE0 isElliptic_E0 hspec hg_ne).symm.trans hpt)
  change pCf 1 g = iG; rw [hgf]; simp [f]

private noncomputable def conjIsog (α : EllipticEnd curveE1) : EllipticEnd curveE0 := by
  refine ⟨fun L _ _ => (dualIsogMap L).comp ((α.1 L).comp (isogMap L)), ?_⟩
  have hnat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra QGauss L₁] [Algebra QGauss L₂]
      (σ : L₁ →ₐ[QGauss] L₂) (P : (curveE0.toAffine.baseChange L₁).Point),
      dualIsogMap L₂ (α.1 L₂ (isogMap L₂
        (Point.map (R := QGauss) (S := QGauss) σ P))) =
      Point.map (R := QGauss) (S := QGauss) σ
        (dualIsogMap L₁ (α.1 L₁ (isogMap L₁ P))) := fun L₁ L₂ _ _ _ _ σ P => by
    rw [isogMap_natural σ P, α.2.1 L₁ L₂ σ, dualIsogMap_natural σ]
  refine ⟨hnat, ?_⟩
  rcases α.2.2 with hα0 | ⟨p₁, q₁, p₂, q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁, hq₂⟩, hrat⟩
  · exact Or.inl fun L _ _ P => by simp [hα0 L]
  · let a₁ : MvPolynomial (Fin 2) QGauss := mpX 0 ^ 2 - mpX 0 + 2
    let b₁ : MvPolynomial (Fin 2) QGauss := mpX 0 - 1
    let a₂ : MvPolynomial (Fin 2) QGauss :=
      mpX 1 * (mpX 0 ^ 2 - 2 * mpX 0 - 1)
    let b₂ : MvPolynomial (Fin 2) QGauss := (mpX 0 - 1) ^ 2
    let bd : MvPolynomial (Fin 2) QGauss := b₁ * b₂
    obtain ⟨N₁, P₁, hP₁⟩ := mvPoly_rat_subst a₁ b₁ a₂ b₂ p₁
    obtain ⟨M₁, Q₁, hQ₁⟩ := mvPoly_rat_subst a₁ b₁ a₂ b₂ q₁
    obtain ⟨N₂, P₂, hP₂⟩ := mvPoly_rat_subst a₁ b₁ a₂ b₂ p₂
    obtain ⟨M₂, Q₂, hQ₂⟩ := mvPoly_rat_subst a₁ b₁ a₂ b₂ q₂
    let U₁ := P₁ * bd ^ M₁; let V₁ := Q₁ * bd ^ N₁
    let U₂ := P₂ * bd ^ M₂; let V₂ := Q₂ * bd ^ N₂
    let Lg : Type := FractionRing (PowerSeries QGauss)
    let ιg := algebraMap (PowerSeries QGauss) Lg
    let ptG : Fin 2 → Lg :=
      ![ιg pX / ιg (wW curveE0), -1 / ιg (wW curveE0)]
    have hnsG : (curveE0.toAffine.baseChange Lg).Nonsingular (ptG 0) (ptG 1) :=
      genPt_ns curveE0 isElliptic_E0
    let evG : MvPolynomial (Fin 2) QGauss → Lg :=
      fun P => mpE ptG (mpM (algebraMap QGauss Lg) P)
    have hb₁G : evG b₁ ≠ 0 := by
      obtain ⟨hxg, _, hxgo, _⟩ := frOrd_gen_x_y curveE0
      intro hk
      have h1 : ptG 0 = 1 := sub_eq_zero.mp (by simpa [evG, b₁] using hk)
      have ho : frOrd (one_ne_zero (α := Lg)) = 0 :=
        frOrd_unique one_ne_zero (k := 0) (u := 1) one_ne_zero (by simp)
      obtain ⟨u, hu, eu⟩ := (frFactor (one_ne_zero (α := Lg))).choose_spec
      have : frOrd hxg = 0 := (frOrd_unique hxg hu (h1.trans eu)).trans ho
      omega
    have hb₂G : evG b₂ ≠ 0 := by simp only [evG, b₂, map_pow]; exact pow_ne_zero 2 hb₁G
    have hbdG : evG bd ≠ 0 := by simp only [evG, bd, map_mul]; exact mul_ne_zero hb₁G hb₂G
    let psi1K : PowerSeries QGauss := pMp (cSub curveW).subtype psi1R
    have hpsi1_cc : pCC psi1K = 0 := by
      rw [← pCf0, PowerSeries.coeff_map,
        pCf0, psi1R_spec.1, map_zero]
    have hpsi1_ne : psi1K ≠ 0 := fun hk => one_ne_zero (α := QGauss) <| by
      have : pCf 1 psi1K = 1 := by
        rw [PowerSeries.coeff_map, psi1R_spec.2, map_one]
      rw [hk, map_zero] at this; exact this.symm
    have hisogG :
        evG a₁ / evG b₁ = ιg psi1K / ιg (pSb psi1K (wW curveE1)) ∧
        evG a₂ / evG b₂ = -1 / ιg (pSb psi1K (wW curveE1)) := by
      obtain ⟨_, _, hif⟩ := isogMap_formalPt (pX : PowerSeries QGauss)
        pCCX PowerSeries.X_ne_zero
      obtain ⟨_, hio⟩ := isogMap_of_ne Lg hnsG (fun hk => hb₁G (by simp [evG, b₁, hk]))
      have hX : pSb (pX : PowerSeries QGauss) psi1K = psi1K :=
        ps_subst_X_self psi1K
      have hpt0 : fPt curveE0 isElliptic_E0
          (pCCX : mCC (pX : PowerSeries QGauss) = 0)
          PowerSeries.X_ne_zero = Point.some (ptG 0) (ptG 1) hnsG := by
        dsimp only [fPt, ptG]; congr 2 <;> rw [ps_subst_X_self]
      have hif' := (congr_arg (isogMap Lg) hpt0.symm).trans hif
      have heq := hio.symm.trans hif'
      dsimp only [fPt] at heq
      rw [Point.some.injEq] at heq
      change _ = ιg (pSb pX psi1K) / _ ∧
        _ = -1 / ιg (pSb (pSb pX psi1K) _) at heq
      rw [hX] at heq
      exact ⟨(by simp [evG, a₁, b₁] : evG a₁ / evG b₁ = _).trans heq.1,
        (by simp [evG, a₂, b₂] : evG a₂ / evG b₂ = _).trans heq.2⟩
    have hq_pull : ∀ q : MvPolynomial (Fin 2) QGauss,
        mpE
          ![ιg pX / ιg (wW curveE1), -1 / ιg (wW curveE1)]
          (mpM (algebraMap QGauss Lg) q) ≠ 0 →
        mpE ![evG a₁ / evG b₁, evG a₂ / evG b₂]
          (mpM (algebraMap QGauss Lg) q) ≠ 0 := fun q hq => by
      let τ : Lg →ₐ[QGauss] Lg :=
        liftSubstAlgHom (fun _ : Unit => hpsi1_cc) (subst_one_inj hpsi1_cc hpsi1_ne)
      have hτ_pt : ![evG a₁ / evG b₁, evG a₂ / evG b₂] =
          fun i => τ (![ιg pX / ιg (wW curveE1),
            -1 / ιg (wW curveE1)] i) := by
        have hτs := liftSubstAlgHom_coe (fun _ : Unit => hpsi1_cc)
          (subst_one_inj hpsi1_cc hpsi1_ne)
        have hX : mSb (fun _ : Unit => psi1K)
            (pX : PowerSeries QGauss) = psi1K :=
          PowerSeries.subst_X (hasSubst_of_cc hpsi1_cc)
        funext i; fin_cases i
        · change evG a₁ / evG b₁ = τ (ιg pX / ιg (wW curveE1))
          rw [hisogG.1, map_div₀]
          exact congr_arg₂ (· / ·) ((hτs _).trans (congr_arg _ hX)).symm (hτs _).symm
        · change evG a₂ / evG b₂ = τ (-1 / ιg (wW curveE1))
          rw [hisogG.2, map_div₀, map_neg, map_one]
          exact congr_arg (-1 / ·) (hτs _).symm
      have hmap : ∀ r : MvPolynomial (Fin 2) QGauss,
          mpE ![evG a₁ / evG b₁, evG a₂ / evG b₂]
            (mpM (algebraMap QGauss Lg) r) =
          τ (mpE
            ![ιg pX / ιg (wW curveE1), -1 / ιg (wW curveE1)]
            (mpM (algebraMap QGauss Lg) r)) := fun r => by
        rw [hτ_pt]; induction r using MvPolynomial.induction_on with
        | C c => simp [τ.commutes]
        | add u v hu hv => simp only [map_add, hu, hv]
        | mul_X u i hu => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hu]
      rw [hmap q]; exact fun hk => hq (τ.injective (hk.trans (map_zero τ).symm))
    let _ : CharZero Lg := charZero_of_qgauss Lg
    have hptG_eq : (![ptG 0, ptG 1] : Fin 2 → Lg) = ptG := by ext i; fin_cases i <;> rfl
    have hQ₁G : evG Q₁ ≠ 0 := by
      let _ := fL₀; let _ := aL₀
      have hq := hQ₁ Lg (ptG 0) (ptG 1) (by simpa only [hptG_eq] using hb₁G)
        (by simpa only [hptG_eq] using hb₂G)
      dsimp only at hq; simp only [hptG_eq] at hq
      change mpE ptG _ ≠ 0; rw [← hq]
      exact mul_ne_zero (pow_ne_zero M₁ (mul_ne_zero hb₁G hb₂G))
        (hq_pull q₁ (eval_genPt_ne_zero curveE1 hns₀.left hq₁))
    have hQ₂G : evG Q₂ ≠ 0 := by
      let _ := fL₀; let _ := aL₀
      have hq := hQ₂ Lg (ptG 0) (ptG 1) (by simpa only [hptG_eq] using hb₁G)
        (by simpa only [hptG_eq] using hb₂G)
      dsimp only at hq; simp only [hptG_eq] at hq
      change mpE ptG _ ≠ 0; rw [← hq]
      exact mul_ne_zero (pow_ne_zero M₂ (mul_ne_zero hb₁G hb₂G))
        (hq_pull q₂ (eval_genPt_ne_zero curveE1 hns₀.left hq₂))
    let guard : MvPolynomial (Fin 2) QGauss := b₁ * Q₁ * Q₂
    have hguardG : evG guard ≠ 0 := by
      simp only [evG, guard, map_mul]; exact mul_ne_zero (mul_ne_zero hb₁G hQ₁G) hQ₂G
    by_cases hU2 : evG (U₁ + 2 * V₁) ≠ 0
    · let Xn := (U₁ + V₁) ^ 2 * guard
      let Xd := 4 * V₁ * (U₁ + 2 * V₁) * guard
      let Yn := U₂ * (U₁ + V₁) * (U₁ + 3 * V₁) * guard
      let Yd := 8 * V₂ * (U₁ + 2 * V₁) ^ 2 * guard
      have hV₁G : evG V₁ ≠ 0 := by
        simp only [evG, V₁, map_mul, map_pow]; exact mul_ne_zero hQ₁G (pow_ne_zero N₁ hbdG)
      have hV₂G : evG V₂ ≠ 0 := by
        simp only [evG, V₂, map_mul, map_pow]; exact mul_ne_zero hQ₂G (pow_ne_zero N₂ hbdG)
      have hXdG : evG Xd ≠ 0 := by
        rw [show evG Xd = 4 * evG V₁ * evG (U₁ + 2 * V₁) * evG guard by
          simp only [evG, Xd, map_mul, map_ofNat]]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hV₁G) hU2) hguardG
      have hYdG : evG Yd ≠ 0 := by
        rw [show evG Yd = 8 * evG V₂ * evG (U₁ + 2 * V₁) ^ 2 * evG guard by
          simp only [evG, Yd, map_mul, map_pow, map_ofNat]]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hV₂G) (pow_ne_zero 2 hU2)) hguardG
      refine Or.inr ⟨Xn, Xd, Yn, Yd,
        ⟨Lg, inferInstance, inferInstance, ptG 0, ptG 1, hnsG, hXdG, hYdG⟩,
        fun L _ _ x y h hXdL _ => ?_⟩
      let _ : CharZero L := charZero_of_qgauss L
      let ev : MvPolynomial (Fin 2) QGauss → L :=
        fun P => mpE ![x, y] (mpM (algebraMap QGauss L) P)
      have hfX : ev Xd = 4 * ev V₁ * ev (U₁ + 2 * V₁) * (ev b₁ * ev Q₁ * ev Q₂) := by
        simp [ev, Xd, guard]
      have hb₁L : ev b₁ ≠ 0 := fun hk => hXdL (by change ev _ = 0; rw [hfX, hk]; ring)
      have hQ₁L : ev Q₁ ≠ 0 := fun hk => hXdL (by change ev _ = 0; rw [hfX, hk]; ring)
      have hQ₂L : ev Q₂ ≠ 0 := fun hk => hXdL (by change ev _ = 0; rw [hfX, hk]; ring)
      have hV₁L : ev V₁ ≠ 0 := fun hk => hXdL (by change ev _ = 0; rw [hfX, hk]; ring)
      have hU2L : ev (U₁ + 2 * V₁) ≠ 0 := fun hk => hXdL (by change ev _ = 0; rw [hfX, hk]; ring)
      have hb₂L : ev b₂ ≠ 0 := by simp only [ev, b₂, map_pow]; exact pow_ne_zero 2 hb₁L
      have hV₂L : ev V₂ ≠ 0 := by simp only [ev, V₂, bd, map_mul, map_pow]; exact mul_ne_zero hQ₂L (pow_ne_zero N₂ (mul_ne_zero hb₁L hb₂L))
      have hguardL : ev guard ≠ 0 := by simp only [ev, guard, map_mul]; exact mul_ne_zero (mul_ne_zero hb₁L hQ₁L) hQ₂L
      obtain ⟨hi, hei⟩ := isogMap_of_ne L h (fun hk => hb₁L (by simp [ev, b₁, hk]))
      have hq₁L : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₁) ≠ 0 := fun hk =>
        hQ₁L (by have hq := hQ₁ L x y hb₁L hb₂L; dsimp only at hq; dsimp only [ev]; rw [← hq, hk, mul_zero])
      have hq₂L : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₂) ≠ 0 := fun hk =>
        hQ₂L (by have hq := hQ₂ L x y hb₁L hb₂L; dsimp only at hq; dsimp only [ev]; rw [← hq, hk, mul_zero])
      have hi' : (curveE1.toAffine.baseChange L).Nonsingular (ev a₁ / ev b₁) (ev a₂ / ev b₂) := by
        convert hi using 1 <;> simp [ev, a₁, b₁, a₂, b₂]
      obtain ⟨hα', heα⟩ := hrat L (ev a₁ / ev b₁) (ev a₂ / ev b₂) hi' hq₁L hq₂L
      have hs_eq : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) p₁) /
          mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₁) = ev U₁ / ev V₁ := by
        rw [div_eq_div_iff hq₁L hV₁L]
        have e1 := hP₁ L x y hb₁L hb₂L; have e2 := hQ₁ L x y hb₁L hb₂L
        have hU : ev U₁ = ev P₁ * (ev b₁ * ev b₂) ^ M₁ := by simp [ev, U₁, bd]
        have hV : ev V₁ = ev Q₁ * (ev b₁ * ev b₂) ^ N₁ := by simp [ev, V₁, bd]
        dsimp only at e1 e2; dsimp only [ev] at hU hV ⊢; rw [hU, hV, ← e1, ← e2]; ring
      have hY_eq : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) p₂) /
          mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₂) = ev U₂ / ev V₂ := by
        rw [div_eq_div_iff hq₂L hV₂L]
        have e1 := hP₂ L x y hb₁L hb₂L; have e2 := hQ₂ L x y hb₁L hb₂L
        have hU : ev U₂ = ev P₂ * (ev b₁ * ev b₂) ^ M₂ := by simp [ev, U₂, bd]
        have hV : ev V₂ = ev Q₂ * (ev b₁ * ev b₂) ^ N₂ := by simp [ev, V₂, bd]
        dsimp only at e1 e2; dsimp only [ev] at hU hV ⊢; rw [hU, hV, ← e1, ← e2]; ring
      have hU2L' : ev U₁ + 2 * ev V₁ ≠ 0 := by simpa [ev] using hU2L
      have hs_ne : ev U₁ / ev V₁ ≠ -2 := fun hk =>
        hU2L' (by linear_combination (div_eq_iff hV₁L).mp hk)
      have hα'' : (curveE1.toAffine.baseChange L).Nonsingular (ev U₁ / ev V₁) (ev U₂ / ev V₂) :=
        hs_eq ▸ hY_eq ▸ hα'
      obtain ⟨hd', hed⟩ := dualIsogMap_of_ne L hα'' hs_ne
      have hx_fin : (ev U₁ / ev V₁ + 1) ^ 2 / (4 * (ev U₁ / ev V₁ + 2)) = ev Xn / ev Xd := by
        have h4L : (4 : L) ≠ 0 := by norm_num
        have h1 : ev Xn = (ev U₁ + ev V₁) ^ 2 * ev guard := by simp [ev, Xn]
        have h2 : ev Xd = 4 * ev V₁ * (ev U₁ + 2 * ev V₁) * ev guard := by simp [ev, Xd]
        rw [h1, h2]; field_simp [hV₁L, hU2L', h4L, hguardL]
      have hy_fin : (ev U₂ / ev V₂) * (ev U₁ / ev V₁ + 1) * (ev U₁ / ev V₁ + 3) /
          (8 * (ev U₁ / ev V₁ + 2) ^ 2) = ev Yn / ev Yd := by
        have h8L : (8 : L) ≠ 0 := by norm_num
        have h1 : ev Yn = ev U₂ * (ev U₁ + ev V₁) * (ev U₁ + 3 * ev V₁) * ev guard := by
          simp [ev, Yn]
        have h2 : ev Yd = 8 * ev V₂ * (ev U₁ + 2 * ev V₁) ^ 2 * ev guard := by simp [ev, Yd]
        rw [h1, h2]; field_simp [hV₁L, hV₂L, hU2L', h8L, hguardL]
      refine ⟨hx_fin ▸ hy_fin ▸ hd', ?_⟩
      change dualIsogMap L (α.1 L (isogMap L _)) = _
      rw [hei, show Point.some _ _ hi =
        Point.some _ _ hi' from by
          rw [Point.some.injEq]
          exact ⟨by simp [ev, a₁, b₁], by simp [ev, a₂, b₂]⟩, heα,
        show Point.some _ _ hα' =
          Point.some _ _ hα'' from by
            rw [Point.some.injEq]; exact ⟨hs_eq, hY_eq⟩,
        hed, Point.some.injEq]
      exact ⟨hx_fin, hy_fin⟩
    · push Not at hU2
      refine Or.inl (eq_zero_of_open_vanish curveE0 isElliptic_E0
        (fun L _ _ => (dualIsogMap L).comp ((α.1 L).comp (isogMap L))) hnat guard hguardG ?_)
      intro L _ _ x y h hgL
      let ev : MvPolynomial (Fin 2) QGauss → L :=
        fun P => mpE ![x, y] (mpM (algebraMap QGauss L) P)
      have hfg : ev guard = ev b₁ * ev Q₁ * ev Q₂ := by simp [ev, guard]
      have hb₁L : ev b₁ ≠ 0 := fun hk => hgL (by change ev _ = 0; rw [hfg, hk]; ring)
      have hQ₁L : ev Q₁ ≠ 0 := fun hk => hgL (by change ev _ = 0; rw [hfg, hk]; ring)
      have hQ₂L : ev Q₂ ≠ 0 := fun hk => hgL (by change ev _ = 0; rw [hfg, hk]; ring)
      have hb₂L : ev b₂ ≠ 0 := by simp only [ev, b₂, map_pow]; exact pow_ne_zero 2 hb₁L
      have hV₁L : ev V₁ ≠ 0 := by simp only [ev, V₁, bd, map_mul, map_pow]; exact mul_ne_zero hQ₁L (pow_ne_zero N₁ (mul_ne_zero hb₁L hb₂L))
      have hU2L : ev (U₁ + 2 * V₁) = 0 := by
        by_contra hne; exact (eval_genPt_ne_zero curveE0 h.left hne) hU2
      obtain ⟨hi, hei⟩ := isogMap_of_ne L h (fun hk => hb₁L (by simp [ev, b₁, hk]))
      have hq₁L : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₁) ≠ 0 := fun hk =>
        hQ₁L (by have hq := hQ₁ L x y hb₁L hb₂L; dsimp only at hq; dsimp only [ev]; rw [← hq, hk, mul_zero])
      have hq₂L : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₂) ≠ 0 := fun hk =>
        hQ₂L (by have hq := hQ₂ L x y hb₁L hb₂L; dsimp only at hq; dsimp only [ev]; rw [← hq, hk, mul_zero])
      have hi' : (curveE1.toAffine.baseChange L).Nonsingular (ev a₁ / ev b₁) (ev a₂ / ev b₂) := by
        convert hi using 1 <;> simp [ev, a₁, b₁, a₂, b₂]
      obtain ⟨hα', heα⟩ := hrat L (ev a₁ / ev b₁) (ev a₂ / ev b₂) hi' hq₁L hq₂L
      have hs_m2 : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) p₁) /
          mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
          (mpM (algebraMap QGauss L) q₁) = -2 := by
        have hs_eq : mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
            (mpM (algebraMap QGauss L) p₁) /
            mpE ![ev a₁ / ev b₁, ev a₂ / ev b₂]
            (mpM (algebraMap QGauss L) q₁) = ev U₁ / ev V₁ := by
          rw [div_eq_div_iff hq₁L hV₁L]
          have e1 := hP₁ L x y hb₁L hb₂L; have e2 := hQ₁ L x y hb₁L hb₂L
          have hU : ev U₁ = ev P₁ * (ev b₁ * ev b₂) ^ M₁ := by simp [ev, U₁, bd]
          have hV : ev V₁ = ev Q₁ * (ev b₁ * ev b₂) ^ N₁ := by simp [ev, V₁, bd]
          dsimp only at e1 e2; dsimp only [ev] at hU hV ⊢; rw [hU, hV, ← e1, ← e2]; ring
        rw [hs_eq, div_eq_iff hV₁L]
        have : ev U₁ + 2 * ev V₁ = 0 := by simpa [ev] using hU2L
        linear_combination this
      change dualIsogMap L (α.1 L (isogMap L _)) = 0
      rw [hei, show Point.some _ _ hi =
        Point.some _ _ hi' from by
          rw [Point.some.injEq]
          exact ⟨by simp [ev, a₁, b₁], by simp [ev, a₂, b₂]⟩, heα,
        show Point.some _ _ hα' =
          Point.some (-2) _ (hs_m2 ▸ hα') from by
            rw [Point.some.injEq]; exact ⟨hs_m2, rfl⟩,
        dualIsogMap_neg_two]

private lemma endSlope_conjIsog (α : EllipticEnd curveE1) :
    eSl curveE0 isElliptic_E0 (conjIsog α) =
      2 * eSl curveE1 isElliptic_E1 α := by
  let f := (ex_ifs curveE1 isElliptic_E1 α).choose
  have hf := (ex_ifs curveE1 isElliptic_E1 α).choose_spec
  let g := (ex_ifs curveE0 isElliptic_E0 (conjIsog α)).choose
  have hg := (ex_ifs curveE0 isElliptic_E0 (conjIsog α)).choose_spec
  let Lg := FractionRing (PowerSeries QGauss)
  have hz0 : mCC (pX : PowerSeries QGauss) = 0 := pCCX
  have hz_ne : (pX : PowerSeries QGauss) ≠ 0 := PowerSeries.X_ne_zero
  by_cases hf0 : f = 0
  · have hf' : IsInducedFormalSeries curveE1 α f := hf
    have hα0 := ifs_eq0 curveE1 isElliptic_E1 (hf0 ▸ hf')
    have hcg0 : IsInducedFormalSeries curveE0 (conjIsog α) 0 :=
      ⟨fge_zero curveE0 isElliptic_E0,
        Or.inl ⟨fun L _ _ P => by simp [conjIsog, hα0 L], rfl⟩⟩
    rw [esl_of_ind curveE0 isElliptic_E0 hcg0]
    change pCf 1 0 = 2 * pCf 1 f; simp [hf0]
  · let psi1K : PowerSeries QGauss := pMp (cSub curveW).subtype psi1R
    have hpsi1_cc : pCC psi1K = 0 := by
      rw [← pCf0, PowerSeries.coeff_map,
        pCf0, psi1R_spec.1, map_zero]
    have hpsi1_c1 : pCf 1 psi1K = 1 := by
      rw [PowerSeries.coeff_map, psi1R_spec.2, map_one]
    have hpsi1_ne : psi1K ≠ 0 :=
      fun hk => one_ne_zero (by rw [hk, map_zero] at hpsi1_c1; exact hpsi1_c1.symm)
    obtain ⟨_, _, hisogX⟩ := isogMap_formalPt (pX : PowerSeries QGauss) hz0 hz_ne
    have hisogX' : isogMap Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne) =
        fPt curveE1 isElliptic_E1 hpsi1_cc hpsi1_ne :=
      hisogX.trans (by dsimp only [fPt]; congr 2 <;> rw [ps_subst_X_self psi1K])
    have hα_pt := inducedFormalSeries_formalPt_subst curveE1 isElliptic_E1 hf hf0 hpsi1_cc hpsi1_ne
    have hu_cc : pCC (pSb psi1K f) = 0 :=
      cc_sub0 hpsi1_cc hf.1.1
    have hu_ne : (pSb psi1K f : PowerSeries QGauss) ≠ 0 :=
      fun hk => hf0 (subst_one_eq_zero hpsi1_cc hpsi1_ne hk)
    have h2_pt := zsmul_formalPt curveE1 isElliptic_E1 2 hu_cc hu_ne
    rw [dif_neg (by norm_num : (2 : ℤ) ≠ 0)] at h2_pt
    have h2u_cc : mCC
        (pSb (pSb psi1K f) (iFE curveE1 2)) = 0 :=
      cc_sub0 hu_cc (iFE_spec curveE1 isElliptic_E1 2).1.1
    have h2u_ne : (pSb (pSb psi1K f) (iFE curveE1 2) :
        PowerSeries QGauss) ≠ 0 := fun hk => (two_ne_zero (α := QGauss)) <| by
      have h0 := subst_one_eq_zero hu_cc hu_ne hk
      simpa [h0] using ((iFE_spec curveE1 isElliptic_E1 2).2).symm
    have hlhs : isogMap Lg ((conjIsog α).1 Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne)) =
        fPt curveE1 isElliptic_E1 h2u_cc h2u_ne := by
      change isogMap Lg (dualIsogMap Lg (α.1 Lg (isogMap Lg _))) = _
      refine (isog_comp_dualIsog Lg _).trans ?_
      rw [hisogX', hα_pt]
      refine (?_ : _ = (2 : ℤ) • _).trans h2_pt
      exact (pt_add_congr _ _ _ _).trans (two_zsmul _).symm
    have hg_ne : g ≠ 0 := fun hk => by
      rw [ifs_eq0 curveE0 isElliptic_E0 (hk ▸ (hg : IsInducedFormalSeries _ _ g)) Lg
        (fPt curveE0 isElliptic_E0 hz0 hz_ne), map_zero] at hlhs
      exact nomatch hlhs.symm
    obtain ⟨hgp0, hgp_ne, hisogG⟩ := isogMap_formalPt g hg.1.1 hg_ne
    have hrhs : isogMap Lg ((conjIsog α).1 Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne)) =
        fPt curveE1 isElliptic_E1 hgp0 hgp_ne := by
      rw [ifs_fpt curveE0 isElliptic_E0 hg hg_ne]; exact hisogG
    have hser := formalPt_eq_of_x_div_y curveE1 isElliptic_E1 hgp0 hgp_ne _ _ (hrhs.symm.trans hlhs)
    have hc1 := congr_arg (pCf 1) hser
    rw [cf1_sub hg.1.1, hpsi1_c1, one_mul, cf1_sub hu_cc,
      cf1_sub hpsi1_cc, hpsi1_c1, mul_one,
      (iFE_spec curveE1 isElliptic_E1 2).2] at hc1
    change pCf 1 g = 2 * pCf 1 f; linear_combination hc1

private noncomputable def cm2iEnd : EllipticEnd curveE1 := by
  refine ⟨fun L _ _ => (isogMap L).comp ((-cmIMap L).comp (dualIsogMap L)), ?_⟩
  have hnat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra QGauss L₁] [Algebra QGauss L₂]
      (σ : L₁ →ₐ[QGauss] L₂) (P : (curveE1.toAffine.baseChange L₁).Point),
      isogMap L₂ ((-cmIMap L₂) (dualIsogMap L₂
        (Point.map (R := QGauss) (S := QGauss) σ P))) =
      Point.map (R := QGauss) (S := QGauss) σ
        (isogMap L₁ ((-cmIMap L₁) (dualIsogMap L₁ P))) := fun L₁ L₂ _ _ _ _ σ P => by
    simp only [AddMonoidHom.neg_apply]
    have hc := cmIEnd.2.1 L₁ L₂ σ (dualIsogMap L₁ P)
    change cmIMap L₂ _ = _ at hc
    rw [dualIsogMap_natural σ P, hc, map_neg (isogMap L₂), map_neg (isogMap L₁), isogMap_natural σ, map_neg]; rfl
  refine ⟨hnat, ?_⟩
  let s : MvPolynomial (Fin 2) QGauss := mpX 0
  let Y : MvPolynomial (Fin 2) QGauss := mpX 1
  let u := (s + 1) ^ 2
  let v := 4 * (s + 2)
  let Xn := -(u ^ 2 + u * v + 2 * v ^ 2)
  let Xd := v * (u + v)
  let Yn := mpC iG * Y * (s + 1) * (s + 3) * (u ^ 2 + 2 * u * v - v ^ 2)
  let Yd := 8 * (s + 2) ^ 2 * (u + v) ^ 2
  let Lg : Type := FractionRing (PowerSeries QGauss)
  let ιg := algebraMap (PowerSeries QGauss) Lg
  let ptG : Fin 2 → Lg :=
    ![ιg pX / ιg (wW curveE1), -1 / ιg (wW curveE1)]
  have hnsG : (curveE1.toAffine.baseChange Lg).Nonsingular (ptG 0) (ptG 1) :=
    genPt_ns curveE1 isElliptic_E1
  obtain ⟨hxg, _, hxgo, _⟩ := frOrd_gen_x_y curveE1
  have hnotC : ∀ c : QGauss, ptG 0 ≠ algebraMap QGauss Lg c := fun c hc => by
    by_cases hc0 : c = 0
    · exact hxg (hc.trans (by rw [hc0, map_zero]))
    · have hc_ne : algebraMap QGauss Lg c ≠ 0 := hc ▸ hxg
      have ho : frOrd hc_ne = 0 :=
        frOrd_unique hc_ne (k := 0) (u := pC c) (by simpa using hc0) (by simp; rfl)
      obtain ⟨w, hw, ew⟩ := (frFactor hc_ne).choose_spec
      have : frOrd hxg = 0 := (frOrd_unique hxg hw (hc.trans ew)).trans ho
      omega
  let _ : CharZero Lg := charZero_of_qgauss Lg
  have hsub2G : ptG 0 + 2 ≠ 0 := fun hk => hnotC (-2) (by simp [map_ofNat]; linear_combination hk)
  have hsub3G : ptG 0 + 3 ≠ 0 := fun hk => hnotC (-3) (by simp [map_ofNat]; linear_combination hk)
  have hXdG : mpE ptG (mpM (algebraMap QGauss Lg) Xd) ≠ 0 := by
    rw [show mpE ptG (mpM (algebraMap QGauss Lg) Xd) =
      4 * (ptG 0 + 2) * ((ptG 0 + 1) ^ 2 + 4 * (ptG 0 + 2)) by simp [Xd, u, v, s]]
    rw [show (ptG 0 + 1) ^ 2 + 4 * (ptG 0 + 2) = (ptG 0 + 3) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsub2G) (pow_ne_zero 2 hsub3G)
  have hYdG : mpE ptG (mpM (algebraMap QGauss Lg) Yd) ≠ 0 := by
    rw [show mpE ptG (mpM (algebraMap QGauss Lg) Yd) =
      8 * (ptG 0 + 2) ^ 2 * ((ptG 0 + 1) ^ 2 + 4 * (ptG 0 + 2)) ^ 2 by simp [Yd, u, v, s]]
    rw [show (ptG 0 + 1) ^ 2 + 4 * (ptG 0 + 2) = (ptG 0 + 3) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub2G))
      (pow_ne_zero 2 (pow_ne_zero 2 hsub3G))
  refine Or.inr ⟨Xn, Xd, Yn, Yd,
    ⟨Lg, inferInstance, inferInstance, ptG 0, ptG 1, hnsG, hXdG, hYdG⟩,
    fun L _ _ x y h hXdL _ => ?_⟩
  let _ : CharZero L := charZero_of_qgauss L
  have hXd_v : mpE ![x, y] (mpM (algebraMap QGauss L) Xd) =
      4 * (x + 2) * ((x + 1) ^ 2 + 4 * (x + 2)) := by simp [Xd, u, v, s]
  have hs2 : x + 2 ≠ 0 := fun hk => hXdL (by rw [hXd_v, hk]; ring)
  have huv : (x + 1) ^ 2 + 4 * (x + 2) ≠ 0 := fun hk => hXdL (by rw [hXd_v, hk]; ring)
  have h4L : (4 : L) ≠ 0 := by norm_num
  have h8L : (8 : L) ≠ 0 := by norm_num
  have hv0 : 4 * (x + 2) ≠ 0 := mul_ne_zero h4L hs2
  obtain ⟨hd, hed⟩ := dualIsogMap_of_ne L h (fun hk => hs2 (by linear_combination hk))
  have hx'_ne : -((x + 1) ^ 2 / (4 * (x + 2))) ≠ 1 := fun hk =>
    huv (by linear_combination (div_eq_iff hv0).mp (neg_eq_iff_eq_neg.mp hk))
  have hcm_ns : (curveE0.toAffine.baseChange L).Nonsingular
      (-((x + 1) ^ 2 / (4 * (x + 2))))
      (algebraMap QGauss L iG * (y * (x + 1) * (x + 3) / (8 * (x + 2) ^ 2))) :=
    ns_of_eq curveE0 isElliptic_E0 <| by
      have he := (Affine.equation_iff _ _).mp hd.left
      have hj : (algebraMap QGauss L iG) ^ 2 = -1 := by
        rw [← map_pow, iG_sq, map_neg, map_one]
      rw [Affine.equation_iff]
      simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE0, map_zero, map_neg,
        map_one] at he ⊢
      linear_combination -he + (y * (x + 1) * (x + 3) / (8 * (x + 2) ^ 2)) ^ 2 * hj
  have hneg_cm : (-cmIMap L) (Point.some _ _ hd) =
      Point.some _ _ hcm_ns := by
    simp only [AddMonoidHom.neg_apply, cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Point.neg_some, Point.some.injEq,
      Affine.negY,
      show (curveE0.toAffine.baseChange L).a₁ = 0 from map_zero _,
      show (curveE0.toAffine.baseChange L).a₃ = 0 from map_zero _]
    exact ⟨trivial, by ring⟩
  obtain ⟨hi, hei⟩ := isogMap_of_ne L hcm_ns hx'_ne
  have hex : ((-((x + 1) ^ 2 / (4 * (x + 2)))) ^ 2 - (-((x + 1) ^ 2 / (4 * (x + 2)))) + 2) /
      (-((x + 1) ^ 2 / (4 * (x + 2))) - 1) =
      mpE ![x, y] (mpM (algebraMap QGauss L) Xn) /
      mpE ![x, y] (mpM (algebraMap QGauss L) Xd) := by
    have h1 : mpE ![x, y] (mpM (algebraMap QGauss L) Xn) =
        -((x + 1) ^ 4 + (x + 1) ^ 2 * (4 * (x + 2)) + 2 * (4 * (x + 2)) ^ 2) := by
      simp [Xn, u, v, s]; ring
    have hsub' : -((x + 1) ^ 2 / (4 * (x + 2))) - 1 =
        -((x + 1) ^ 2 + 4 * (x + 2)) / (4 * (x + 2)) := by field_simp [hv0]; ring
    rw [h1, hXd_v, hsub']; field_simp [hv0, huv]; ring
  have hey : algebraMap QGauss L iG * (y * (x + 1) * (x + 3) / (8 * (x + 2) ^ 2)) *
      ((-((x + 1) ^ 2 / (4 * (x + 2)))) ^ 2 - 2 * (-((x + 1) ^ 2 / (4 * (x + 2)))) - 1) /
      (-((x + 1) ^ 2 / (4 * (x + 2))) - 1) ^ 2 =
      mpE ![x, y] (mpM (algebraMap QGauss L) Yn) /
      mpE ![x, y] (mpM (algebraMap QGauss L) Yd) := by
    have h1 : mpE ![x, y] (mpM (algebraMap QGauss L) Yn) =
        algebraMap QGauss L iG * y * (x + 1) * (x + 3) *
          (((x + 1) ^ 2) ^ 2 + 2 * (x + 1) ^ 2 * (4 * (x + 2)) - (4 * (x + 2)) ^ 2) := by
      simp [Yn, Y, u, v, s]
    have h2 : mpE ![x, y] (mpM (algebraMap QGauss L) Yd) =
        8 * (x + 2) ^ 2 * ((x + 1) ^ 2 + 4 * (x + 2)) ^ 2 := by simp [Yd, u, v, s]
    have hsub' : -((x + 1) ^ 2 / (4 * (x + 2))) - 1 =
        -((x + 1) ^ 2 + 4 * (x + 2)) / (4 * (x + 2)) := by field_simp [hv0]; ring
    rw [h1, h2, hsub']; field_simp [hs2, h4L, h8L, huv]; ring
  refine ⟨hex ▸ hey ▸ hi, ?_⟩
  change isogMap L ((-cmIMap L) (dualIsogMap L _)) = _
  rw [hed, hneg_cm, hei, Point.some.injEq]; exact ⟨hex, hey⟩

private lemma endSlope_cm2iEnd :
    eSl curveE1 isElliptic_E1 cm2iEnd = 2 * iG := by
  let f := (ex_ifs curveE1 isElliptic_E1 cm2iEnd).choose
  have hf := (ex_ifs curveE1 isElliptic_E1 cm2iEnd).choose_spec
  let Lg := FractionRing (PowerSeries QGauss)
  have hz0 : mCC (pX : PowerSeries QGauss) = 0 := pCCX
  have hz_ne : (pX : PowerSeries QGauss) ≠ 0 := PowerSeries.X_ne_zero
  let psi1K : PowerSeries QGauss := pMp (cSub curveW).subtype psi1R
  have hpsi1_cc : pCC psi1K = 0 := by
    rw [← pCf0, PowerSeries.coeff_map,
      pCf0, psi1R_spec.1, map_zero]
  have hpsi1_c1 : pCf 1 psi1K = 1 := by
    rw [PowerSeries.coeff_map, psi1R_spec.2, map_one]
  have hpsi1_ne : psi1K ≠ 0 :=
    fun hk => one_ne_zero (by rw [hk, map_zero] at hpsi1_c1; exact hpsi1_c1.symm)
  obtain ⟨_, _, hisogX⟩ := isogMap_formalPt (pX : PowerSeries QGauss) hz0 hz_ne
  have hisogX' : isogMap Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne) =
      fPt curveE1 isElliptic_E1 hpsi1_cc hpsi1_ne :=
    hisogX.trans (by dsimp only [fPt]; congr 2 <;> rw [ps_subst_X_self psi1K])
  let d2 : PowerSeries QGauss := iFE curveE0 2
  have hd2_cc : pCC d2 = 0 :=
    (iFE_spec curveE0 isElliptic_E0 2).1.1
  have hd2_c1 : pCf 1 d2 = 2 := by
    simpa using (iFE_spec curveE0 isElliptic_E0 2).2
  have hd2_ne : d2 ≠ 0 :=
    fun hk => (two_ne_zero (α := QGauss)) (by rw [hk, map_zero] at hd2_c1; exact hd2_c1.symm)
  let gcm := (ex_ifs curveE0 isElliptic_E0 negCmIEnd).choose
  have hgcm := (ex_ifs curveE0 isElliptic_E0 negCmIEnd).choose_spec
  have hgcm_c1 : pCf 1 gcm = iG := endSlope_negCmIEnd
  have hgcm_ne : gcm ≠ 0 := fun hk => by
    rw [hk, map_zero] at hgcm_c1
    have := congr_arg QGauss.im hgcm_c1; simp [iG] at this
  have hcm_d2 := inducedFormalSeries_formalPt_subst curveE0 isElliptic_E0 hgcm hgcm_ne hd2_cc hd2_ne
  have hu_cc : pCC (pSb d2 gcm) = 0 :=
    cc_sub0 hd2_cc hgcm.1.1
  have hu_ne : (pSb d2 gcm : PowerSeries QGauss) ≠ 0 :=
    fun hk => hgcm_ne (subst_one_eq_zero hd2_cc hd2_ne hk)
  obtain ⟨hup0, hup_ne, hisogU⟩ := isogMap_formalPt (pSb d2 gcm) hu_cc hu_ne
  have hlhs : cm2iEnd.1 Lg (fPt curveE1 isElliptic_E1 hpsi1_cc hpsi1_ne) =
      fPt curveE1 isElliptic_E1 hup0 hup_ne := by
    rw [← hisogX']
    have hdbl : fPt curveE0 isElliptic_E0 hz0 hz_ne +
        fPt curveE0 isElliptic_E0 hz0 hz_ne =
        fPt curveE0 isElliptic_E0 hd2_cc hd2_ne := formalPt_dbl curveE0 isElliptic_E0
    have hstep : dualIsogMap Lg (isogMap Lg (fPt curveE0 isElliptic_E0 hz0 hz_ne)) =
        fPt curveE0 isElliptic_E0 hd2_cc hd2_ne := by
      exact (dualIsog_comp_isog Lg _).trans ((pt_add_congr _ _ _ _).trans hdbl)
    exact (congr_arg (fun Q => isogMap Lg (-(cmIMap Lg Q))) hstep).trans
      ((congr_arg (isogMap Lg) hcm_d2).trans hisogU)
  have hf_ne : f ≠ 0 := fun hk => by
    have hf' : IsInducedFormalSeries curveE1 cm2iEnd f := hf
    have h0 := ifs_eq0 curveE1 isElliptic_E1 (hk ▸ hf') Lg
      (fPt curveE1 isElliptic_E1 hpsi1_cc hpsi1_ne)
    rw [hlhs] at h0; exact nomatch h0
  have hrhs := inducedFormalSeries_formalPt_subst curveE1 isElliptic_E1 hf hf_ne hpsi1_cc hpsi1_ne
  have hser := formalPt_eq_of_x_div_y curveE1 isElliptic_E1 _ _ hup0 hup_ne (hrhs.symm.trans hlhs)
  have hc1 := congr_arg (pCf 1) hser
  rw [cf1_sub hpsi1_cc, hpsi1_c1, mul_one, cf1_sub hu_cc, hpsi1_c1,
    one_mul, cf1_sub hd2_cc, hgcm_c1, hd2_c1, mul_comm] at hc1
  exact hc1

private noncomputable def conjIsoW (φ : EllipticEnd curveW) : EllipticEnd curveE1 := by
  refine ⟨fun L _ _ =>
      (isoWEquiv L).symm.toAddMonoidHom.comp ((φ.1 L).comp (isoWEquiv L).toAddMonoidHom), ?_⟩
  have hiso_nat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra QGauss L₁] [Algebra QGauss L₂]
      (σ : L₁ →ₐ[QGauss] L₂) (P : (curveE1.toAffine.baseChange L₁).Point),
      isoWEquiv L₂ (Point.map (R := QGauss) (S := QGauss) σ P) =
        Point.map (R := QGauss) (S := QGauss) σ (isoWEquiv L₁ P) := by
    intro L₁ L₂ _ _ _ _ σ P; cases P with
    | zero => rfl
    | some s Y h =>
      rw [Point.map_some]; dsimp only [isoWEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [Point.map_some, Point.some.injEq]; simp [σ.commutes]
  have hsym_nat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra QGauss L₁] [Algebra QGauss L₂]
      (σ : L₁ →ₐ[QGauss] L₂) (Q : (curveW.toAffine.baseChange L₁).Point),
      (isoWEquiv L₂).symm (Point.map (R := QGauss) (S := QGauss) σ Q) =
        Point.map (R := QGauss) (S := QGauss) σ ((isoWEquiv L₁).symm Q) := by
    intro L₁ L₂ _ _ _ _ σ Q; cases Q with
    | zero => rfl
    | some x y h =>
      rw [Point.map_some]; change Point.some _ _ _ = Point.map _ (Point.some _ _ _)
      rw [Point.map_some, Point.some.injEq]; simp [σ.commutes]
  refine ⟨fun L₁ L₂ _ _ _ _ σ P => by
    change (isoWEquiv L₂).symm (φ.1 L₂ (isoWEquiv L₂ _)) = _
    rw [hiso_nat, φ.2.1 L₁ L₂ σ, hsym_nat]; rfl, ?_⟩
  rcases φ.2.2 with hφ0 | ⟨p₁, q₁, p₂, q₂, ⟨L₀, fL₀, aL₀, x₀, y₀, hns₀, hq₁, hq₂⟩, hrat⟩
  · exact Or.inl fun L _ _ P => by change (isoWEquiv L).symm (φ.1 L _) = 0; rw [hφ0 L]; rfl
  · let a₁ : MvPolynomial (Fin 2) QGauss := mpX 0 - mpC iG
    let a₂ : MvPolynomial (Fin 2) QGauss :=
      mpX 1 - mpC iG * (mpX 0 - mpC iG)
    let sub : MvPolynomial (Fin 2) QGauss → MvPolynomial (Fin 2) QGauss :=
      MvPolynomial.eval₂ mpC ![a₁, a₂]
    have hev : ∀ (P : MvPolynomial (Fin 2) QGauss) (L : Type) [Field L] [Algebra QGauss L]
        (s Y : L),
        mpE ![s, Y] (mpM (algebraMap QGauss L) (sub P)) =
          mpE ![s - algebraMap QGauss L iG,
            Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
            (mpM (algebraMap QGauss L) P) := fun P L _ _ s Y => by
      induction P using MvPolynomial.induction_on with
      | C c => simp [sub]
      | add u v hu hv => simp [sub, MvPolynomial.eval₂_add, hu, hv]
      | mul_X u i hu =>
        fin_cases i <;> simp [sub, a₁, a₂, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hu]
    let _ := fL₀; let _ := aL₀
    let j₀ := algebraMap QGauss L₀ iG
    have hns1 : (curveE1.toAffine.baseChange L₀).Nonsingular (x₀ + j₀) (y₀ + j₀ * x₀) := by
      cases hQ : (isoWEquiv L₀).symm (Point.some x₀ y₀ hns₀) with
      | zero => simp [isoWEquiv] at hQ
      | some a b hab =>
        have : a = x₀ + j₀ ∧ b = y₀ + j₀ * x₀ := Point.some.inj hQ.symm
        rcases this with ⟨ha', hb'⟩; subst ha'; subst hb'; exact hab
    have hq₁' : mpE ![x₀ + j₀, y₀ + j₀ * x₀]
        (mpM (algebraMap QGauss L₀) (sub q₁)) ≠ 0 := by
      rw [hev, show (![x₀ + j₀ - j₀, y₀ + j₀ * x₀ - j₀ * (x₀ + j₀ - j₀)] : Fin 2 → L₀) =
        ![x₀, y₀] by ext i; fin_cases i <;> (dsimp; ring)]; exact hq₁
    have hq₂' : mpE ![x₀ + j₀, y₀ + j₀ * x₀]
        (mpM (algebraMap QGauss L₀) (sub q₂)) ≠ 0 := by
      rw [hev, show (![x₀ + j₀ - j₀, y₀ + j₀ * x₀ - j₀ * (x₀ + j₀ - j₀)] : Fin 2 → L₀) =
        ![x₀, y₀] by ext i; fin_cases i <;> (dsimp; ring)]; exact hq₂
    refine Or.inr ⟨sub p₁ + mpC iG * sub q₁, sub q₁,
      sub p₂ * sub q₁ + mpC iG * sub p₁ * sub q₂, sub q₁ * sub q₂,
      ⟨L₀, fL₀, aL₀, x₀ + j₀, y₀ + j₀ * x₀, hns1, hq₁',
        by rw [map_mul, map_mul]; exact mul_ne_zero hq₁' hq₂'⟩,
      fun L _ _ s Y h h1 h12 => ?_⟩
    rw [map_mul, map_mul] at h12
    have h2 := right_ne_zero_of_mul h12
    rw [hev] at h1 h2
    have hW_ns : (curveW.toAffine.baseChange L).Nonsingular (s - algebraMap QGauss L iG)
        (Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)) := by
      cases hP : isoWEquiv L (Point.some s Y h) with
      | zero => simp [isoWEquiv] at hP
      | some a b hab =>
        have : a = s - algebraMap QGauss L iG ∧
            b = Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG) := by
          exact Point.some.inj hP.symm
        rcases this with ⟨ha', hb'⟩; subst ha'; subst hb'; exact hab
    obtain ⟨h', heφ⟩ := hrat L _ _ hW_ns h1 h2
    have hx_e : mpE ![s - algebraMap QGauss L iG,
          Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
          (mpM (algebraMap QGauss L) p₁) /
        mpE ![s - algebraMap QGauss L iG,
          Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
          (mpM (algebraMap QGauss L) q₁) + algebraMap QGauss L iG =
        mpE ![s, Y]
          (mpM (algebraMap QGauss L) (sub p₁ + mpC iG * sub q₁)) /
        mpE ![s, Y] (mpM (algebraMap QGauss L) (sub q₁)) := by
      simp only [map_add, map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C, hev]
      field_simp [h1]
    have hy_e : mpE ![s - algebraMap QGauss L iG,
          Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
          (mpM (algebraMap QGauss L) p₂) /
        mpE ![s - algebraMap QGauss L iG,
          Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
          (mpM (algebraMap QGauss L) q₂) +
        algebraMap QGauss L iG *
          (mpE ![s - algebraMap QGauss L iG,
            Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
            (mpM (algebraMap QGauss L) p₁) /
          mpE ![s - algebraMap QGauss L iG,
            Y - algebraMap QGauss L iG * (s - algebraMap QGauss L iG)]
            (mpM (algebraMap QGauss L) q₁)) =
        mpE ![s, Y] (mpM (algebraMap QGauss L)
          (sub p₂ * sub q₁ + mpC iG * sub p₁ * sub q₂)) /
        mpE ![s, Y]
          (mpM (algebraMap QGauss L) (sub q₁ * sub q₂)) := by
      simp only [map_add, map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C, hev]
      field_simp [h1, h2]
    change ∃ h'', (isoWEquiv L).symm (φ.1 L (isoWEquiv L _)) =
      Point.some _ _ h''
    have hiso_s : isoWEquiv L (Point.some s Y h) =
        Point.some _ _ hW_ns := rfl
    rw [hiso_s, heφ]
    cases hres : (isoWEquiv L).symm (Point.some _ _ h') with
    | zero => simp [isoWEquiv] at hres
    | some a b hab =>
      obtain ⟨ha', hb'⟩ := Point.some.inj hres.symm
      exact ⟨hx_e ▸ hy_e ▸ ha' ▸ hb' ▸ hab, by
        rw [Point.some.injEq]
        exact ⟨ha'.trans hx_e, hb'.trans hy_e⟩⟩

private lemma endSlope_conjIsoW (φ : EllipticEnd curveW) :
    eSl curveE1 isElliptic_E1 (conjIsoW φ) =
      eSl curveW isElliptic_W φ := by
  let f := (ex_ifs curveW isElliptic_W φ).choose
  have hf := (ex_ifs curveW isElliptic_W φ).choose_spec
  let g := (ex_ifs curveE1 isElliptic_E1 (conjIsoW φ)).choose
  have hg := (ex_ifs curveE1 isElliptic_E1 (conjIsoW φ)).choose_spec
  by_cases hf0 : f = 0
  · have hf' : IsInducedFormalSeries curveW φ f := hf
    have hφ0 := ifs_eq0 curveW isElliptic_W (hf0 ▸ hf')
    have h0 : IsInducedFormalSeries curveE1 (conjIsoW φ) 0 :=
      ⟨fge_zero curveE1 isElliptic_E1,
        Or.inl ⟨fun L _ _ P => by change (isoWEquiv L).symm (φ.1 L _) = 0; rw [hφ0 L]; rfl, rfl⟩⟩
    rw [esl_of_ind curveE1 isElliptic_E1 h0]
    change pCf 1 0 = pCf 1 f; simp [hf0]
  · let Lg := FractionRing (PowerSeries QGauss)
    have hz0 : mCC (pX : PowerSeries QGauss) = 0 := pCCX
    have hz_ne : (pX : PowerSeries QGauss) ≠ 0 := PowerSeries.X_ne_zero
    let psi2K : PowerSeries QGauss := pMp (cSub curveW).subtype psi2R
    have hpsi2_cc : pCC psi2K = 0 := by
      rw [← pCf0, PowerSeries.coeff_map,
        pCf0, psi2R_spec.1, map_zero]
    have hpsi2_c1 : pCf 1 psi2K = 1 := by
      rw [PowerSeries.coeff_map, psi2R_spec.2, map_one]
    have hpsi2_ne : psi2K ≠ 0 :=
      fun hk => one_ne_zero (by rw [hk, map_zero] at hpsi2_c1; exact hpsi2_c1.symm)
    obtain ⟨_, _, hisoX⟩ := isoW_formalPt (pX : PowerSeries QGauss) hz0 hz_ne
    have hisoX' : isoWEquiv Lg (fPt curveE1 isElliptic_E1 hz0 hz_ne) =
        fPt curveW isElliptic_W hpsi2_cc hpsi2_ne :=
      hisoX.trans (by dsimp only [fPt]; congr 2 <;> rw [ps_subst_X_self psi2K])
    have hsub_pt := inducedFormalSeries_formalPt_subst curveW isElliptic_W hf hf0 hpsi2_cc hpsi2_ne
    have hfp_cc : mCC (pSb psi2K f) = 0 :=
      cc_sub0 hpsi2_cc hf.1.1
    have hfp_ne : (pSb psi2K f : PowerSeries QGauss) ≠ 0 :=
      fun hk => hf0 (subst_one_eq_zero hpsi2_cc hpsi2_ne hk)
    have hlhs : isoWEquiv Lg ((conjIsoW φ).1 Lg (fPt curveE1 isElliptic_E1 hz0 hz_ne)) =
        fPt curveW isElliptic_W hfp_cc hfp_ne := by
      have hri := (isoWEquiv Lg).right_inv
        (φ.1 Lg (isoWEquiv Lg (fPt curveE1 isElliptic_E1 hz0 hz_ne)))
      exact hri.trans (by rw [hisoX']; exact hsub_pt)
    have hg_ne : g ≠ 0 := fun hk => by
      rw [ifs_eq0 curveE1 isElliptic_E1 (hk ▸ (hg : IsInducedFormalSeries _ _ g)) Lg
        (fPt curveE1 isElliptic_E1 hz0 hz_ne), show isoWEquiv Lg 0 = 0 from rfl] at hlhs
      exact nomatch hlhs.symm
    obtain ⟨hgp0, hgp_ne, hisoG⟩ := isoW_formalPt g hg.1.1 hg_ne
    have hrhs : isoWEquiv Lg ((conjIsoW φ).1 Lg (fPt curveE1 isElliptic_E1 hz0 hz_ne)) =
        fPt curveW isElliptic_W hgp0 hgp_ne := by
      rw [ifs_fpt curveE1 isElliptic_E1 hg hg_ne]; exact hisoG
    have hser := formalPt_eq_of_x_div_y curveW isElliptic_W hgp0 hgp_ne _ _ (hrhs.symm.trans hlhs)
    have hc1 := congr_arg (pCf 1) hser
    rw [cf1_sub hg.1.1, hpsi2_c1, one_mul,
      cf1_sub hpsi2_cc, hpsi2_c1, mul_one] at hc1
    exact hc1

private abbrev Lem : Type := { p : ℝ × ℝ // p.2 ^ 2 + p.1 ^ 4 = 1 }

private lemma lem_closure_ring (a c₁ u c₂ : ℝ) (e1 : c₁ ^ 2 = 1 - a ^ 4)
    (e2 : c₂ ^ 2 = 1 - u ^ 4) :
    (c₁ * c₂ * (1 - a ^ 2 * u ^ 2) - 2 * a * u * (a ^ 2 + u ^ 2)) ^ 2 +
      (a * c₂ + u * c₁) ^ 4 = (1 + a ^ 2 * u ^ 2) ^ 4 := by
  have h1 : (c₁ * c₂ * (1 - a ^ 2 * u ^ 2) - 2 * a * u * (a ^ 2 + u ^ 2)) ^ 2 =
      c₁ ^ 2 * c₂ ^ 2 * (1 - a ^ 2 * u ^ 2) ^ 2 -
      4 * a * u * (a ^ 2 + u ^ 2) * (1 - a ^ 2 * u ^ 2) * (c₁ * c₂) +
      4 * a ^ 2 * u ^ 2 * (a ^ 2 + u ^ 2) ^ 2 := by ring
  have h2 : (a * c₂ + u * c₁) ^ 4 =
      a ^ 4 * (c₂ ^ 2) ^ 2 + 4 * a ^ 3 * u * c₂ ^ 2 * (c₁ * c₂) +
      6 * a ^ 2 * u ^ 2 * c₁ ^ 2 * c₂ ^ 2 + 4 * a * u ^ 3 * c₁ ^ 2 * (c₁ * c₂) +
      u ^ 4 * (c₁ ^ 2) ^ 2 := by ring
  rw [h1, h2, e1, e2]; ring

private lemma lem_chord_y_ring (a c₁ u c₂ : ℝ) (e1 : c₁ ^ 2 = 1 - a ^ 4)
    (e2 : c₂ ^ 2 = 1 - u ^ 4) :
    let d := 1 + a ^ 2 * u ^ 2
    let sn := a * c₂ + u * c₁
    let cn := c₁ * c₂ * (1 - a ^ 2 * u ^ 2) - 2 * a * u * (a ^ 2 + u ^ 2)
    (c₁ * u ^ 3 - c₂ * a ^ 3) * (a ^ 2 * d ^ 2 - sn ^ 2) * sn -
      c₁ * u * (a ^ 2 - u ^ 2) * sn ^ 3 =
      a ^ 3 * u * (a ^ 2 - u ^ 2) * cn * d := by
  intro d sn cn; dsimp only [d, sn, cn]
  linear_combination (-1 * a ^ 2 * u ^ 4 * c₁ ^ 2 - 2 * a ^ 3 * u ^ 3 * c₁ * c₂ + 2 * a ^ 4 * u ^ 6 + 1 * a ^ 6 * u ^ 4 + 1 * a ^ 6 * u ^ 8) * e1 + (2 * a ^ 5 * u * c₁ * c₂ + 1 * a ^ 6 * c₂ ^ 2 - 1 * a ^ 6 * u ^ 4 - 2 * a ^ 8 * u ^ 2 - 1 * a ^ 10 * u ^ 4) * e2

private noncomputable def lemAdd (p q : Lem) : Lem :=
  let a := p.1.1; let c₁ := p.1.2; let u := q.1.1; let c₂ := q.1.2
  let d := 1 + a ^ 2 * u ^ 2
  ⟨((a * c₂ + u * c₁) / d,
    (c₁ * c₂ * (1 - a ^ 2 * u ^ 2) - 2 * a * u * (a ^ 2 + u ^ 2)) / d ^ 2), by
    have hd : d ≠ 0 := by dsimp [d]; positivity
    dsimp only
    rw [div_pow, div_pow, show (d ^ 2) ^ 2 = d ^ 4 by ring, ← add_div, div_eq_one_iff_eq (pow_ne_zero 4 hd)]
    exact lem_closure_ring a c₁ u c₂ (by linarith [p.2]) (by linarith [q.2])⟩

private noncomputable def lemMul : ℕ → Lem → Lem
  | 0, _ => ⟨(0, 1), by norm_num⟩
  | n + 1, p => lemAdd (lemMul n p) p

private lemma algebraMap_qgauss_iG : algebraMap QGauss ℂ iG = Complex.I := by
  change ((0 : ℚ) : ℂ) + ((1 : ℚ) : ℂ) * Complex.I = Complex.I; simp

private lemma curveE0_real_ns {x y : ℝ} (h : y ^ 2 = x ^ 3 - x) :
    (curveE0.toAffine.baseChange ℂ).Nonsingular (x : ℂ) (y : ℂ) :=
  ns_of_eq curveE0 isElliptic_E0 <| by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE0, map_zero, map_neg, map_one]
    have hC : (y : ℂ) ^ 2 = (x : ℂ) ^ 3 - (x : ℂ) := by exact_mod_cast h
    linear_combination hC

private noncomputable def lemToE0 (p : Lem) : (curveE0.toAffine.baseChange ℂ).Point :=
  if hs : p.1.1 = 0 then 0
  else Point.some ((1 / p.1.1 ^ 2 : ℝ) : ℂ)
    ((-p.1.2 / p.1.1 ^ 3 : ℝ) : ℂ) <| curveE0_real_ns <| by
      have e : p.1.2 ^ 2 = 1 - p.1.1 ^ 4 := by linarith [p.2]
      field_simp [hs]; linear_combination e

private lemma pt_add_of_Y_eq {F : Type*} [Field F] {W' : Affine F}
    {x₁ x₂ y₁ y₂ : F} {h₁ : W'.Nonsingular x₁ y₁} {h₂ : W'.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = W'.negY x₂ y₂) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
  subst hx; exact Point.add_of_Y_eq rfl hy

private lemma lemToE0_add (p q : Lem) : lemToE0 (lemAdd p q) = lemToE0 p + lemToE0 q := by
  rcases p with ⟨⟨a, c₁⟩, hp⟩; rcases q with ⟨⟨u, c₂⟩, hq⟩
  dsimp only at hp hq
  have e1 : c₁ ^ 2 = 1 - a ^ 4 := by linarith
  have e2 : c₂ ^ 2 = 1 - u ^ 4 := by linarith
  have ha0_ax : (curveE0.toAffine.baseChange ℂ).a₁ = 0 ∧
      (curveE0.toAffine.baseChange ℂ).a₂ = 0 ∧
      (curveE0.toAffine.baseChange ℂ).a₃ = 0 ∧
      (curveE0.toAffine.baseChange ℂ).a₄ = -1 :=
    ⟨map_zero _, map_zero _, map_zero _, by change algebraMap QGauss ℂ (-1) = -1; rw [map_neg, map_one]⟩
  have hunit : ∀ (s c : ℝ) (h : c ^ 2 + s ^ 4 = 1) (hs : s ≠ 0),
      lemToE0 ⟨(-s, -c), by dsimp; linarith⟩ = lemToE0 ⟨(s, c), h⟩ := fun s c h hs => by
    simp only [lemToE0, dif_neg hs, dif_neg (neg_ne_zero.mpr hs),
      Point.some.injEq]
    exact ⟨by push_cast; ring, by
      have : -(-c) / (-s) ^ 3 = -c / s ^ 3 := by rw [neg_neg, pow_succ (-s) 2, neg_sq, mul_neg, ← pow_succ, div_neg, neg_div]
      exact_mod_cast this⟩
  have hleft0 : ∀ (c : ℝ) (hc : c ^ 2 + 0 ^ 4 = 1) (r : Lem),
      lemToE0 (lemAdd ⟨(0, c), hc⟩ r) = lemToE0 r := fun c hc r => by
    rcases r with ⟨⟨s, t⟩, hr⟩
    by_cases hs : s = 0
    · subst hs; simp [lemToE0, lemAdd]
    · rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by linarith) with rfl | rfl
      · have he : lemAdd ⟨(0, 1), hc⟩ ⟨(s, t), hr⟩ = ⟨(s, t), hr⟩ := by
          apply Subtype.ext; ext <;> (dsimp [lemAdd]; ring)
        rw [he]
      · have he : lemAdd ⟨(0, -1), hc⟩ ⟨(s, t), hr⟩ = ⟨(-s, -t), by dsimp at hr ⊢; linarith⟩ := by
          apply Subtype.ext; ext <;> (dsimp [lemAdd]; ring)
        rw [he]; exact hunit s t hr hs
  by_cases ha : a = 0
  · subst ha; rw [hleft0 c₁ hp, show lemToE0 ⟨(0, c₁), hp⟩ = 0 from dif_pos rfl, zero_add]
  · by_cases hu : u = 0
    · subst hu
      have hcomm : lemAdd ⟨(a, c₁), hp⟩ ⟨(0, c₂), hq⟩ = lemAdd ⟨(0, c₂), hq⟩ ⟨(a, c₁), hp⟩ := by
        apply Subtype.ext; ext <;> (dsimp [lemAdd]; ring)
      rw [hcomm, hleft0 c₂ hq, show lemToE0 ⟨(0, c₂), hq⟩ = 0 from dif_pos rfl, add_zero]
    · let d : ℝ := 1 + a ^ 2 * u ^ 2
      have hd : d ≠ 0 := by dsimp [d]; positivity
      by_cases hsq : a ^ 2 = u ^ 2
      · have hc_sq : c₁ ^ 2 = c₂ ^ 2 := by
          rw [e1, e2]; congr 1; linear_combination (a ^ 2 + u ^ 2) * hsq
        have hcase : (u = a ∧ c₂ = -c₁) ∨ (u = -a ∧ c₂ = c₁) ∨
            (u = a ∧ c₂ = c₁) ∨ (u = -a ∧ c₂ = -c₁) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inl ⟨rfl, by ring⟩
          · exact Or.inr (Or.inl ⟨by ring, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by ring, by ring⟩))
        rcases hcase with ⟨hu_e, hc_e⟩ | ⟨hu_e, hc_e⟩ | hsame
        · simp only [hu_e, hc_e]
          have hs0 : (a * -c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2) = 0 := by ring
          dsimp only [lemToE0, lemAdd]
          simp only [dif_pos hs0, dif_neg ha]; change (0 : (curveE0.toAffine.baseChange ℂ).Point) = _
          symm; refine pt_add_of_Y_eq (rfl : ((1 / a ^ 2 : ℝ) : ℂ) = _) ?_
          simp only [Affine.negY]; rw [ha0_ax.1, ha0_ax.2.2.1]; push_cast; ring
        · simp only [hu_e, hc_e]
          have hs0 : (a * c₁ + -a * c₁) / (1 + a ^ 2 * (-a) ^ 2) = 0 := by ring
          dsimp only [lemToE0, lemAdd]
          rw [dif_pos hs0, dif_neg ha, dif_neg (neg_ne_zero.mpr ha)]
          change (0 : (curveE0.toAffine.baseChange ℂ).Point) = _
          symm; refine pt_add_of_Y_eq (by push_cast; ring) ?_
          simp only [Affine.negY]; rw [ha0_ax.1, ha0_ax.2.2.1, zero_mul, sub_zero, sub_zero]
          have : -c₁ / a ^ 3 = -(-c₁ / (-a) ^ 3) := by rw [pow_succ (-a) 2, neg_sq, mul_neg, ← pow_succ, div_neg, neg_neg]
          exact_mod_cast this
        · have hred : lemToE0 (lemAdd ⟨(a, c₁), hp⟩ ⟨(u, c₂), hq⟩) =
              lemToE0 (lemAdd ⟨(a, c₁), hp⟩ ⟨(a, c₁), hp⟩) ∧
              lemToE0 ⟨(u, c₂), hq⟩ = lemToE0 ⟨(a, c₁), hp⟩ := by
            rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
            · refine ⟨?_, hunit a c₁ hp ha⟩
              set r := lemAdd ⟨(a, c₁), hp⟩ ⟨(a, c₁), hp⟩
              have he : lemAdd ⟨(a, c₁), hp⟩ ⟨(-a, -c₁), hq⟩ =
                  ⟨(-r.1.1, -r.1.2), by have := r.2; dsimp; linarith⟩ := by
                apply Subtype.ext; ext <;> (dsimp [r, lemAdd]; ring)
              rw [he]
              by_cases hr0 : r.1.1 = 0
              · simp [lemToE0, hr0]
              · exact hunit r.1.1 r.1.2 r.2 hr0
          rw [hred.1, hred.2]
          by_cases hc0 : c₁ = 0
          · subst hc0
            have hs0 : (a * 0 + a * 0) / (1 + a ^ 2 * a ^ 2) = 0 := by ring
            dsimp only [lemToE0, lemAdd]
            simp only [dif_pos hs0, dif_neg ha]; change (0 : (curveE0.toAffine.baseChange ℂ).Point) = _
            symm; refine pt_add_of_Y_eq rfl ?_
            simp only [Affine.negY]; rw [ha0_ax.1, ha0_ax.2.2.1]; push_cast; ring
          · have hd2 : 1 + a ^ 2 * a ^ 2 ≠ 0 := by positivity
            have h2ac : a * c₁ + a * c₁ ≠ 0 := by
              rw [show a * c₁ + a * c₁ = 2 * a * c₁ by ring]
              exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hc0
            have hs_ne : (a * c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2) ≠ 0 := div_ne_zero h2ac hd2
            dsimp only [lemToE0, lemAdd]; rw [dif_neg hs_ne, dif_neg ha]
            have hy_ne : ((-c₁ / a ^ 3 : ℝ) : ℂ) ≠
                (curveE0.toAffine.baseChange ℂ).negY ((1 / a ^ 2 : ℝ) : ℂ)
                  ((-c₁ / a ^ 3 : ℝ) : ℂ) := by
              simp only [Affine.negY]; rw [ha0_ax.1, ha0_ax.2.2.1, zero_mul, sub_zero, sub_zero]
              intro hk
              have hR : -c₁ / a ^ 3 = -(-c₁ / a ^ 3) := by exact_mod_cast hk
              exact div_ne_zero (neg_ne_zero.mpr hc0) (pow_ne_zero 3 ha) (by linarith)
            symm; refine (Point.add_of_Y_ne hy_ne).trans ?_
            rw [Point.some.injEq, Affine.slope_of_Y_ne rfl hy_ne]
            have hm : (3 * ((1 / a ^ 2 : ℝ) : ℂ) ^ 2 +
                  2 * (curveE0.toAffine.baseChange ℂ).a₂ * ((1 / a ^ 2 : ℝ) : ℂ) +
                  (curveE0.toAffine.baseChange ℂ).a₄ -
                  (curveE0.toAffine.baseChange ℂ).a₁ * ((-c₁ / a ^ 3 : ℝ) : ℂ)) /
                (((-c₁ / a ^ 3 : ℝ) : ℂ) -
                  (curveE0.toAffine.baseChange ℂ).negY ((1 / a ^ 2 : ℝ) : ℂ)
                    ((-c₁ / a ^ 3 : ℝ) : ℂ)) =
                ((-(3 - a ^ 4) / (2 * a * c₁) : ℝ) : ℂ) := by
              simp only [Affine.negY, ha0_ax.1, ha0_ax.2.1, ha0_ax.2.2.1,
                ha0_ax.2.2.2]
              have hR : (3 * (1 / a ^ 2) ^ 2 - 1) / (-c₁ / a ^ 3 - -(-c₁ / a ^ 3)) =
                  -(3 - a ^ 4) / (2 * a * c₁) := by field_simp [ha, hc0]; ring
              have hC : (((3 * (1 / a ^ 2) ^ 2 - 1) / (-c₁ / a ^ 3 - -(-c₁ / a ^ 3)) : ℝ) : ℂ) =
                  ((-(3 - a ^ 4) / (2 * a * c₁) : ℝ) : ℂ) := congr_arg _ hR
              push_cast at hC ⊢; rw [← hC]; ring
            rw [hm]
            have hdx : (curveE0.toAffine.baseChange ℂ).addX ((1 / a ^ 2 : ℝ) : ℂ)
                ((1 / a ^ 2 : ℝ) : ℂ) ((-(3 - a ^ 4) / (2 * a * c₁) : ℝ) : ℂ) =
                ((1 / ((a * c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2)) ^ 2 : ℝ) : ℂ) := by
              simp only [Affine.addX, ha0_ax.1, ha0_ax.2.1, zero_mul, add_zero,
                sub_zero]
              have hR : (-(3 - a ^ 4) / (2 * a * c₁)) ^ 2 - 1 / a ^ 2 - 1 / a ^ 2 =
                  1 / ((a * c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2)) ^ 2 := by
                field_simp [ha, hc0, hd2, h2ac]; rw [e1]; ring
              exact_mod_cast hR
            refine ⟨hdx, ?_⟩
            simp only [Affine.addY, Affine.negAddY,
              Affine.negY, hdx, ha0_ax.1, ha0_ax.2.2.1, zero_mul, sub_zero]
            have hR : -((-(3 - a ^ 4) / (2 * a * c₁)) *
                (1 / ((a * c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2)) ^ 2 - 1 / a ^ 2) +
                (-c₁ / a ^ 3)) =
                -((c₁ * c₁ * (1 - a ^ 2 * a ^ 2) - 2 * a * a * (a ^ 2 + a ^ 2)) /
                  (1 + a ^ 2 * a ^ 2) ^ 2) /
                ((a * c₁ + a * c₁) / (1 + a ^ 2 * a ^ 2)) ^ 3 := by
              have ha4 : a ^ 2 * a ^ 2 = a ^ 4 := by rw [← pow_add]
              have h2a_rw : a * c₁ + a * c₁ = 2 * a * c₁ := by rw [← two_mul, mul_assoc]
              have hd_rw : 1 + a ^ 2 * a ^ 2 = 1 + a ^ 4 := congr_arg (1 + ·) ha4
              rw [h2a_rw, ha4, mul_assoc 2 a a, ← sq a, ← sq c₁]
              have hd2' : 1 + a ^ 4 ≠ 0 := hd_rw ▸ hd2
              have hL8 : -(-(3 - a ^ 4) / (2 * a * c₁) *
                  (1 / (2 * a * c₁ / (1 + a ^ 4)) ^ 2 - 1 / a ^ 2) + -c₁ / a ^ 3) =
                  ((3 - a ^ 4) * ((1 + a ^ 4) ^ 2 - 4 * c₁ ^ 2) + 8 * c₁ ^ 4) /
                    (8 * a ^ 3 * c₁ ^ 3) := by field_simp [ha, hc0, hd2']; ring
              have hR8 : -((c₁ ^ 2 * (1 - a ^ 4) - 2 * a ^ 2 * (a ^ 2 + a ^ 2)) /
                  (1 + a ^ 4) ^ 2) / (2 * a * c₁ / (1 + a ^ 4)) ^ 3 =
                  -((c₁ ^ 2 * (1 - a ^ 4) - 4 * a ^ 4) * (1 + a ^ 4)) /
                    (8 * a ^ 3 * c₁ ^ 3) := by field_simp [ha, hc0, hd2']; ring
              rw [hL8, hR8]; congr 1
              linear_combination (-4 * (3 - a ^ 4) + 8 * (c₁ ^ 2 + 1 - a ^ 4) +
                (1 - a ^ 4) * (1 + a ^ 4)) * e1
            exact_mod_cast hR
      · let sn : ℝ := a * c₂ + u * c₁
        let cn : ℝ := c₁ * c₂ * (1 - a ^ 2 * u ^ 2) - 2 * a * u * (a ^ 2 + u ^ 2)
        have hdiff : a ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
        have hsn : sn ≠ 0 := fun hk => hdiff <| by
          have h1 : a * c₂ = -(u * c₁) := eq_neg_of_add_eq_zero_left hk
          have h2 : a ^ 2 * c₂ ^ 2 = u ^ 2 * c₁ ^ 2 := by
            calc a ^ 2 * c₂ ^ 2 = (a * c₂) ^ 2 := by ring
              _ = u ^ 2 * c₁ ^ 2 := by rw [h1]; ring
          rw [e1, e2] at h2
          exact (mul_eq_zero.mp (show (a ^ 2 - u ^ 2) * d = 0 by
            dsimp [d]; linear_combination h2)).resolve_right hd
        have hs_ne : sn / d ≠ 0 := div_ne_zero hsn hd
        dsimp only [lemToE0]; rw [dif_neg ha, dif_neg hu]
        have hadd_sn : (lemAdd ⟨(a, c₁), hp⟩ ⟨(u, c₂), hq⟩).1.1 = sn / d := rfl
        rw [dif_neg (hadd_sn ▸ hs_ne)]
        have hx_ne : ((1 / a ^ 2 : ℝ) : ℂ) ≠ ((1 / u ^ 2 : ℝ) : ℂ) := fun hk => hsq <| by
          have hR : (1 : ℝ) / a ^ 2 = 1 / u ^ 2 := by exact_mod_cast hk
          field_simp [ha, hu] at hR; exact hR.symm
        symm; refine (Point.add_of_X_ne hx_ne).trans ?_
        rw [Point.some.injEq, Affine.slope_of_X_ne hx_ne]
        have hm : (((-c₁ / a ^ 3 : ℝ) : ℂ) - ((-c₂ / u ^ 3 : ℝ) : ℂ)) /
            (((1 / a ^ 2 : ℝ) : ℂ) - ((1 / u ^ 2 : ℝ) : ℂ)) =
            (((c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2)) : ℝ) : ℂ) := by
          have hR : (-c₁ / a ^ 3 - -c₂ / u ^ 3) / (1 / a ^ 2 - 1 / u ^ 2) =
              (c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2)) := by
            exact (h_lem_alg ha hu hdiff hsn hd e1 e2 rfl rfl).1
          exact_mod_cast hR
        rw [hm]
        have hax : (curveE0.toAffine.baseChange ℂ).addX ((1 / a ^ 2 : ℝ) : ℂ)
            ((1 / u ^ 2 : ℝ) : ℂ)
            (((c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2)) : ℝ) : ℂ) =
            ((1 / (sn / d) ^ 2 : ℝ) : ℂ) := by
          simp only [Affine.addX, ha0_ax.1, ha0_ax.2.1, zero_mul, add_zero,
            sub_zero]
          have hR : ((c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2))) ^ 2 -
              1 / a ^ 2 - 1 / u ^ 2 = 1 / (sn / d) ^ 2 := by
            exact (h_lem_alg ha hu hdiff hsn hd e1 e2 rfl rfl).2
          exact_mod_cast hR
        refine ⟨hax, ?_⟩
        simp only [Affine.addY, Affine.negAddY,
          Affine.negY, hax, ha0_ax.1, ha0_ax.2.2.1, zero_mul, sub_zero]
        have hR : -(((c₁ * u ^ 3 - c₂ * a ^ 3) / (a * u * (a ^ 2 - u ^ 2))) *
            (1 / (sn / d) ^ 2 - 1 / a ^ 2) + (-c₁ / a ^ 3)) =
            -(cn / d ^ 2) / (sn / d) ^ 3 := by
          have hid := lem_chord_y_ring a c₁ u c₂ e1 e2
          dsimp only at hid
          field_simp [ha, hu, hdiff, hsn, hd]
          dsimp only [sn, cn, d] at hid ⊢
          linear_combination -hid
        exact_mod_cast hR

private lemma lemToE0_mul (n : ℕ) (p : Lem) : lemToE0 (lemMul n p) = n • lemToE0 p := by
  induction n with
  | zero => simp [lemMul, lemToE0]
  | succ k ih => rw [lemMul, lemToE0_add, ih, succ_nsmul]

private noncomputable def lemQ1 (t : ℝ) : Lem :=
  let s : ℝ := max 0 (min 1 t)
  ⟨(s, Real.sqrt (1 - s ^ 4)), by
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hs4 : s ^ 4 ≤ 1 := by nlinarith [sq_nonneg s]
    dsimp only; rw [Real.sq_sqrt (by linarith)]; ring⟩

private lemma continuous_lemMul_q1 (n : ℕ) :
    Continuous (fun t : ℝ => (lemMul n (lemQ1 t)).1) := by
  have hq : Continuous (fun t : ℝ => (lemQ1 t).1) := by
    have hs : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hs.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (hs.pow 4)))
  induction n with
  | zero => exact continuous_const
  | succ k ih =>
    have ha := ih.fst; have hc1 := ih.snd; have hu := hq.fst; have hc2 := hq.snd
    have hd : Continuous (fun t : ℝ => 1 + (lemMul k (lemQ1 t)).1.1 ^ 2 * (lemQ1 t).1.1 ^ 2) :=
      continuous_const.add ((ha.pow 2).mul (hu.pow 2))
    have hd0 : ∀ t : ℝ, 1 + (lemMul k (lemQ1 t)).1.1 ^ 2 * (lemQ1 t).1.1 ^ 2 ≠ 0 :=
      fun _ => by positivity
    exact (((ha.mul hc2).add (hu.mul hc1)).div hd hd0).prodMk
      ((((hc1.mul hc2).mul (continuous_const.sub ((ha.pow 2).mul (hu.pow 2)))).sub
        (((continuous_const.mul ha).mul hu).mul ((ha.pow 2).add (hu.pow 2)))).div
        (hd.pow 2) (fun t => pow_ne_zero 2 (hd0 t)))

private lemma exists_lem_q1_div (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (2 ≤ n → s < 1) ∧
      lemMul n (lemQ1 s) = ⟨(1, 0), by norm_num⟩ ∧
      ∀ t : ℝ, 0 < t → t < s →
        0 < (lemMul n (lemQ1 t)).1.1 ∧ 0 < (lemMul n (lemQ1 t)).1.2 := by
  have hq_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < (lemQ1 t).1.1 ∧ 0 < (lemQ1 t).1.2 :=
    fun t ht0 ht1 => by
      have hs : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right ht1.le, max_eq_right ht0.le]
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t, show t ^ 2 < 1 by nlinarith]
      exact ⟨by dsimp [lemQ1]; rw [hs]; exact ht0,
        by dsimp [lemQ1]; rw [hs]; exact Real.sqrt_pos.mpr (by linarith)⟩
  have hmul_zero : ∀ k : ℕ, lemMul k (lemQ1 0) = ⟨(0, 1), by norm_num⟩ := fun k => by
    have hq0 : lemQ1 0 = ⟨(0, 1), by norm_num⟩ := by apply Subtype.ext; simp [lemQ1]
    induction k with
    | zero => rfl
    | succ m ihm => rw [lemMul, ihm, hq0]; apply Subtype.ext; ext <;> (dsimp [lemAdd]; norm_num)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, le_rfl, fun h => by omega, ?_, fun t ht0 ht1 => ?_⟩
    · apply Subtype.ext; simp [lemMul, lemQ1, lemAdd]
    · have heq : lemMul 1 (lemQ1 t) = lemQ1 t := by
        apply Subtype.ext; ext <;> (dsimp [lemMul, lemAdd]; ring)
      rw [heq]; exact hq_pos t ht0 ht1
  | succ m ih =>
    obtain ⟨sk, hsk0, hsk1, _, hsk_eq, hsk_pos⟩ := ih (by omega)
    let g : ℝ → ℝ := fun t => (lemMul (m + 2) (lemQ1 t)).1.2
    have hg_cont : Continuous g := (continuous_lemMul_q1 (m + 2)).snd
    have hg0 : g 0 = 1 := by dsimp [g]; rw [hmul_zero]
    have hg_sk : g sk < 0 := by
      change (lemAdd (lemMul (m + 1) (lemQ1 sk)) (lemQ1 sk)).1.2 < 0
      rw [hsk_eq]
      have hqs : (lemQ1 sk).1.1 = sk := by
        dsimp [lemQ1]; rw [min_eq_right hsk1, max_eq_right hsk0.le]
      dsimp [lemAdd]; rw [hqs]
      rw [show 0 * (lemQ1 sk).1.2 * (1 - 1 ^ 2 * sk ^ 2) - 2 * 1 * sk * (1 ^ 2 + sk ^ 2) =
        -(2 * sk * (1 + sk ^ 2)) by ring]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    let S : Set ℝ := { t ∈ Set.Icc 0 sk | g t ≤ 0 }
    have hS_ne : S.Nonempty := ⟨sk, ⟨hsk0.le, le_rfl⟩, hg_sk.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
    let s := sInf S
    have hs_mem : s ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1.1 fun hk => by
      have : g 0 ≤ 0 := hk ▸ hs_mem.2; linarith
    have hstep_back : ∀ x : ℝ, 0 < x → x ≤ sk → g x < 0 → s < x := fun x hx0 hxsk hgx => by
      obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_lt hg_cont continuous_const).mem_nhds hgx)
      let t := max (x / 2) ((a + x) / 2)
      have ht_lt : t < x := max_lt (by linarith) (by linarith)
      have ht_mem : t ∈ S := ⟨⟨by positivity, (ht_lt.trans_le hxsk).le⟩,
        (hab ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), ht_lt.trans hxb⟩).le⟩
      exact lt_of_le_of_lt (csInf_le hS_bdd ht_mem) ht_lt
    have hs_lt_sk : s < sk := hstep_back sk hsk0 le_rfl hg_sk
    have hgs0 : g s = 0 := le_antisymm hs_mem.2 (by
      by_contra hlt; push Not at hlt
      exact (lt_irrefl s) (hstep_back s hs_pos hs_lt_sk.le hlt))
    have h1_pos : ∀ t : ℝ, 0 < t → t < sk → 0 < (lemMul (m + 2) (lemQ1 t)).1.1 :=
      fun t ht0 htsk => by
        obtain ⟨ha, hc1⟩ := hsk_pos t ht0 htsk
        obtain ⟨hu, hc2⟩ := hq_pos t ht0 (lt_of_lt_of_le htsk hsk1)
        change 0 < (lemAdd (lemMul (m + 1) (lemQ1 t)) (lemQ1 t)).1.1
        dsimp only [lemAdd]; positivity
    have hs_x : (lemMul (m + 2) (lemQ1 s)).1.1 = 1 := by
      have hxpos := h1_pos s hs_pos hs_lt_sk
      have heq : g s ^ 2 + (lemMul (m + 2) (lemQ1 s)).1.1 ^ 4 = 1 :=
        (lemMul (m + 2) (lemQ1 s)).2
      rw [hgs0] at heq
      have hx2 : (lemMul (m + 2) (lemQ1 s)).1.1 ^ 2 = 1 := by
        nlinarith [sq_nonneg ((lemMul (m + 2) (lemQ1 s)).1.1 ^ 2)]
      nlinarith
    refine ⟨s, hs_pos, (hs_lt_sk.trans_le hsk1).le, fun _ => lt_of_lt_of_le hs_lt_sk hsk1,
      Subtype.ext (Prod.ext hs_x hgs0), fun t ht0 hts =>
        ⟨h1_pos t ht0 (hts.trans hs_lt_sk), ?_⟩⟩
    by_contra hle; push Not at hle
    exact not_lt.mpr (csInf_le hS_bdd ⟨⟨ht0.le, (hts.trans hs_lt_sk).le⟩, hle⟩) hts

private lemma exists_real_torsion_E0 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (x y : ℝ) (h : (curveE0.toAffine.baseChange ℂ).Nonsingular (x : ℂ) (y : ℂ)),
      n • Point.some (x : ℂ) (y : ℂ) h = 0 := by
  obtain ⟨s, hs0, _, hsn1, hsn, _⟩ := exists_lem_q1_div n (by omega)
  have hs1 : s < 1 := hsn1 hn
  let p := lemQ1 s
  have hp1 : p.1.1 = s := by dsimp [p, lemQ1]; rw [min_eq_right hs1.le, max_eq_right hs0.le]
  have hp2 : 0 < p.1.2 := by
    have hs4 : s ^ 4 < 1 := by nlinarith [sq_nonneg s, show s ^ 2 < 1 by nlinarith]
    dsimp [p, lemQ1]; rw [min_eq_right hs1.le, max_eq_right hs0.le]
    exact Real.sqrt_pos.mpr (by linarith)
  let q := lemAdd p p
  have hq1 : 0 < q.1.1 := by dsimp [q, lemAdd]; rw [hp1]; positivity
  have hQ_some : ∃ (x y : ℝ) (h : (curveE0.toAffine.baseChange ℂ).Nonsingular (x : ℂ) (y : ℂ)),
      lemToE0 q = Point.some (x : ℂ) (y : ℂ) h := by
    dsimp [lemToE0]; rw [dif_neg hq1.ne']; exact ⟨_, _, _, rfl⟩
  obtain ⟨x, y, h, hQ⟩ := hQ_some
  refine ⟨x, y, h, ?_⟩
  rw [← hQ, show q = lemAdd p p from rfl, lemToE0_add, ← two_nsmul, smul_comm,
    ← lemToE0_mul, hsn, two_nsmul, ← lemToE0_add]
  have h0 : (lemAdd ⟨(1, 0), by norm_num⟩ ⟨(1, 0), by norm_num⟩).1.1 = 0 := by
    dsimp [lemAdd]; norm_num
  simp [lemToE0, h0]

private noncomputable def ptEquivOfEq {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    (he : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst he; exact AddEquiv.refl _

private noncomputable def conjE0Map :
    (curveE0.toAffine.baseChange ℂ).Point →+ (curveE0.toAffine.baseChange ℂ).Point :=
  let W0 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW0 : W0.map (algebraMap ℚ ℂ) = curveE0.map (algebraMap QGauss ℂ) := by
    ext <;> (simp [W0, curveE0]; try rfl)
  let e := ptEquivOfEq hW0
  let σc : ℂ →ₐ[ℚ] ℂ := { starRingEnd ℂ with commutes' := fun r => by simp }
  e.toAddMonoidHom.comp
    ((Point.map (R := ℚ) (S := ℚ) σc :
      (W0.toAffine.baseChange ℂ).Point →+ (W0.toAffine.baseChange ℂ).Point).comp
      e.symm.toAddMonoidHom)

private lemma conjE0Map_some (a b : ℂ)
    (h : (curveE0.toAffine.baseChange ℂ).Nonsingular a b) :
    ∃ h' : (curveE0.toAffine.baseChange ℂ).Nonsingular (starRingEnd ℂ a) (starRingEnd ℂ b),
      conjE0Map (Point.some a b h) =
        Point.some (starRingEnd ℂ a) (starRingEnd ℂ b) h' := by
  have htr : ∀ (W₁ W₂ : WeierstrassCurve ℂ) (he : W₁ = W₂)
      (f : W₁.toAffine.Point →+ W₁.toAffine.Point)
      (hx : W₂.toAffine.Nonsingular a b)
      (hx' : W₁.toAffine.Nonsingular (starRingEnd ℂ a) (starRingEnd ℂ b)),
      (∀ h1 : W₁.toAffine.Nonsingular a b,
        f (Point.some a b h1) =
          Point.some (starRingEnd ℂ a) (starRingEnd ℂ b) hx') →
      ∃ h'' : W₂.toAffine.Nonsingular (starRingEnd ℂ a) (starRingEnd ℂ b),
        ptEquivOfEq he (f ((ptEquivOfEq he).symm (Point.some a b hx))) =
          Point.some (starRingEnd ℂ a) (starRingEnd ℂ b) h'' := by
    intro W₁ _ rfl f hx hx' hf; exact ⟨hx', hf hx⟩
  let W0 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW0 : W0.map (algebraMap ℚ ℂ) = curveE0.map (algebraMap QGauss ℂ) := by
    ext <;> (simp [W0, curveE0]; try rfl)
  let σc : ℂ →ₐ[ℚ] ℂ := { starRingEnd ℂ with commutes' := fun r => by simp }
  have h1 : (W0.toAffine.baseChange ℂ).Nonsingular a b := by
    change (W0.map (algebraMap ℚ ℂ)).toAffine.Nonsingular a b; rwa [hW0]
  have hms := Point.map_some (R := ℚ) (S := ℚ) σc h1
  exact htr _ _ hW0 (Point.map (R := ℚ) (S := ℚ) σc) h _ (fun _ => hms)

private lemma qgauss_natCast (n : ℕ) : (n : QGauss).re = (n : ℚ) ∧ (n : QGauss).im = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact ⟨(show ((k : QGauss) + 1).re = (k : QGauss).re + 1 from rfl).trans (by rw [ih.1]),
      (show ((k : QGauss) + 1).im = (k : QGauss).im + 0 from rfl).trans (by rw [ih.2, add_zero])⟩

private lemma qgauss_intCast (z : ℤ) : (z : QGauss).re = (z : ℚ) ∧ (z : QGauss).im = 0 := by
  cases z with
  | ofNat n => exact qgauss_natCast n
  | negSucc n =>
    simp only [Int.cast_negSucc]
    obtain ⟨hr, hi⟩ := qgauss_natCast (n + 1)
    exact ⟨(show (-(↑(n + 1) : QGauss)).re = -(↑(n + 1) : QGauss).re from rfl).trans
        (by rw [hr, Nat.cast_succ]),
      (show (-(↑(n + 1) : QGauss)).im = -(↑(n + 1) : QGauss).im from rfl).trans
        (by rw [hi, neg_zero])⟩

private lemma endSlope_E0_mem_Zi (β : EllipticEnd curveE0) :
    ∃ a b : ℤ, eSl curveE0 isElliptic_E0 β = (a : QGauss) + (b : QGauss) * iG := by
  let α := eSl curveE0 isElliptic_E0 β
  let m₀ : ℕ := α.re.den * α.im.den
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero α.re.den_nz α.im.den_nz)
  have hclear : ∃ u v : ℤ, ((m₀ : ℤ) : QGauss) * α = (u : QGauss) + (v : QGauss) * iG := by
    refine ⟨α.re.num * (α.im.den : ℤ), α.im.num * (α.re.den : ℤ), QGauss.ext ?_ ?_⟩
    · have hre : ∀ x y : QGauss, (x * y).re = x.re * y.re - x.im * y.im := fun _ _ => rfl
      have had : ∀ x y : QGauss, (x + y).re = x.re + y.re := fun _ _ => rfl
      have hzr : ∀ z : ℤ, (z : QGauss).re = (z : ℚ) := fun z => (qgauss_intCast z).1
      have hzi : ∀ z : ℤ, (z : QGauss).im = 0 := fun z => (qgauss_intCast z).2
      simp only [hre, had, hzr, hzi, iG, m₀]
      have := Rat.mul_den_eq_num α.re; push_cast; linear_combination (α.im.den : ℚ) * this
    · have him : ∀ x y : QGauss, (x * y).im = x.re * y.im + x.im * y.re := fun _ _ => rfl
      have had : ∀ x y : QGauss, (x + y).im = x.im + y.im := fun _ _ => rfl
      have hzr : ∀ z : ℤ, (z : QGauss).re = (z : ℚ) := fun z => (qgauss_intCast z).1
      have hzi : ∀ z : ℤ, (z : QGauss).im = 0 := fun z => (qgauss_intCast z).2
      simp only [him, had, hzr, hzi, iG, m₀]
      have := Rat.mul_den_eq_num α.im; push_cast; linear_combination (α.re.den : ℚ) * this
  have hdesc : ∀ m : ℕ, 1 ≤ m →
      (∃ u v : ℤ, ((m : ℤ) : QGauss) * α = (u : QGauss) + (v : QGauss) * iG) →
      ∃ a b : ℤ, α = (a : QGauss) + (b : QGauss) * iG := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm ⟨u, v, hrel⟩
      by_cases hm1 : m = 1
      · subst hm1; exact ⟨u, v, by simpa using hrel⟩
      · let p : ℕ := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hm1
        obtain ⟨k, hk⟩ := Nat.minFac_dvd m
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · simp at hk; omega
          · exact hkp
        have hk_lt : k < m := by nlinarith [hp.two_le]
        have hlin := end_linear_rel curveE0 isElliptic_E0 β negCmIEnd (m : ℤ) u v
          (by rw [endSlope_negCmIEnd]; exact hrel) ℂ
        have hkill : ∀ P : (curveE0.toAffine.baseChange ℂ).Point, p • P = 0 →
            u • P + v • ((-cmIMap ℂ) P) = 0 := fun P hpP => by
          have h0 : (m : ℤ) • β.1 ℂ P = 0 := by
            rw [hk, Nat.cast_mul, mul_comm, mul_zsmul]
            have hpm : (p : ℤ) • β.1 ℂ P = 0 := by
              rw [natCast_zsmul, ← map_nsmul, hpP, map_zero]
            rw [hpm, zsmul_zero]
          exact (hlin P).symm.trans h0
        have hdvd : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
          by_cases hp2 : p = 2
          · rw [hp2] at hkill ⊢
            have hzmod : ∀ (n : ℤ) (Q : (curveE0.toAffine.baseChange ℂ).Point),
                (2 : ℕ) • Q = 0 → n • Q = (n % 2) • Q := fun n Q hQ => by
              conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
              rw [add_zsmul, mul_comm, mul_zsmul,
                show (2 : ℤ) • Q = (2 : ℕ) • Q from natCast_zsmul Q 2, hQ, zsmul_zero, zero_add]
            have hP1_ns : (curveE0.toAffine.baseChange ℂ).Nonsingular 1 0 := by
              simpa using curveE0_real_ns (x := 1) (y := 0) (by norm_num)
            have hPm1_ns : (curveE0.toAffine.baseChange ℂ).Nonsingular (-1) 0 := by
              simpa using curveE0_real_ns (x := -1) (y := 0) (by norm_num)
            let P1 := Point.some (1 : ℂ) 0 hP1_ns
            let Pm1 := Point.some (-1 : ℂ) 0 hPm1_ns
            have ha01 : (curveE0.toAffine.baseChange ℂ).a₁ = 0 := map_zero _
            have ha03 : (curveE0.toAffine.baseChange ℂ).a₃ = 0 := map_zero _
            have h2P1 : (2 : ℕ) • P1 = 0 := by
              rw [two_nsmul]; refine Point.add_of_Y_eq rfl ?_
              simp only [Affine.negY]; rw [ha01, ha03]; ring
            have h2Pm1 : (2 : ℕ) • Pm1 = 0 := by
              rw [two_nsmul]; refine Point.add_of_Y_eq rfl ?_
              simp only [Affine.negY]; rw [ha01, ha03]; ring
            have hcmP1 : (-cmIMap ℂ) P1 = Pm1 := by
              rw [AddMonoidHom.neg_apply]
              dsimp only [P1, Pm1, cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              rw [Point.neg_some, Point.some.injEq]
              refine ⟨rfl, ?_⟩
              simp only [Affine.negY]; rw [ha01, ha03]; ring
            have hk0 := hkill P1 h2P1
            rw [hcmP1, hzmod u P1 h2P1, hzmod v Pm1 h2Pm1] at hk0
            have hsum_ne : P1 + Pm1 ≠ 0 := by
              rw [Point.add_of_X_ne (by norm_num : (1 : ℂ) ≠ -1)]
              exact fun hk => nomatch hk
            rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hu0 | hu1 <;>
            rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv1
            · exact ⟨Int.dvd_of_emod_eq_zero hu0, Int.dvd_of_emod_eq_zero hv0⟩
            · rw [hu0, hv1] at hk0; simp at hk0
            · rw [hu1, hv0] at hk0; simp at hk0
            · rw [hu1, hv1, one_zsmul, one_zsmul] at hk0; exact absurd hk0 hsum_ne
          · have hp_odd : ¬ (p : ℤ) ∣ 2 := fun hd => by
              have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hd
              have := hp.two_le; omega
            obtain ⟨x, y, hns, hpQ⟩ := exists_real_torsion_E0 p hp.two_le
            let Q := Point.some (x : ℂ) (y : ℂ) hns
            have hQ_ne : Q ≠ 0 := fun h => nomatch h
            have hcmQ_ne : (-cmIMap ℂ) Q ≠ 0 := fun hk => hQ_ne <| by
              have := congr_arg (cmIMap ℂ) hk
              simp [cmIMap_sq] at this
            have hord_kill : ∀ (n : ℤ) (R : (curveE0.toAffine.baseChange ℂ).Point),
                R ≠ 0 → p • R = 0 → n • R = 0 → (p : ℤ) ∣ n := fun n R hR0 hpR hnR => by
              by_contra hnd
              have hd1 : Int.gcd n (p : ℤ) ∣ p :=
                Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (p : ℤ))
              have hg1 : (Int.gcd n (p : ℤ) : ℤ) = 1 := by
                rcases hp.eq_one_or_self_of_dvd _ hd1 with h1 | hself
                · exact_mod_cast h1
                · exact absurd (by rw [← hself]; exact Int.gcd_dvd_left n (p : ℤ)) hnd
              have hbez := Int.gcd_eq_gcd_ab n (p : ℤ)
              rw [hg1] at hbez
              have h1R : (1 : ℤ) • R = 0 := by
                rw [hbez, add_zsmul, mul_comm n, mul_zsmul, hnR, zsmul_zero, zero_add,
                  mul_comm (p : ℤ), mul_zsmul, natCast_zsmul, hpR, zsmul_zero]
              exact hR0 (by simpa using h1R)
            have hcQ : conjE0Map Q = Q := by
              obtain ⟨_, he⟩ := conjE0Map_some (x : ℂ) (y : ℂ) hns
              exact he.trans (by
                rw [Point.some.injEq]
                exact ⟨Complex.conj_ofReal x, Complex.conj_ofReal y⟩)
            have hccmQ : conjE0Map ((-cmIMap ℂ) Q) = -((-cmIMap ℂ) Q) := by
              have hcm_ns : (curveE0.toAffine.baseChange ℂ).Nonsingular (-(x : ℂ))
                  (Complex.I * (y : ℂ)) := by
                cases hP : (-cmIMap ℂ) Q with
                | zero => exact absurd hP hcmQ_ne
                | some a b hab =>
                  have hab' : a = -(x : ℂ) ∧ b = Complex.I * (y : ℂ) := by
                    have : (-cmIMap ℂ) Q = Point.some a b hab := hP
                    simp only [Q, AddMonoidHom.neg_apply, cmIMap, AddMonoidHom.coe_mk,
                      ZeroHom.coe_mk, algebraMap_qgauss_iG, Point.neg_some,
                      Point.some.injEq, Affine.negY,
                      show (curveE0.toAffine.baseChange ℂ).a₁ = 0 from map_zero _,
                      show (curveE0.toAffine.baseChange ℂ).a₃ = 0 from map_zero _] at this
                    exact ⟨this.1.symm, by linear_combination this.2.symm⟩
                  exact hab'.1 ▸ hab'.2 ▸ hab
              have hcm_eq : (-cmIMap ℂ) Q =
                  Point.some (-(x : ℂ)) (Complex.I * (y : ℂ)) hcm_ns := by
                simp only [Q, AddMonoidHom.neg_apply, cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
                  algebraMap_qgauss_iG, Point.neg_some,
                  Point.some.injEq, Affine.negY,
                  show (curveE0.toAffine.baseChange ℂ).a₁ = 0 from map_zero _,
                  show (curveE0.toAffine.baseChange ℂ).a₃ = 0 from map_zero _]
                exact ⟨trivial, by ring⟩
              rw [hcm_eq]
              obtain ⟨_, he⟩ := conjE0Map_some (-(x : ℂ)) (Complex.I * (y : ℂ)) hcm_ns
              refine he.trans ?_
              rw [Point.neg_some, Point.some.injEq]
              simp only [Affine.negY, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
              rw [show (curveE0.toAffine.baseChange ℂ).a₁ = 0 from map_zero _,
                show (curveE0.toAffine.baseChange ℂ).a₃ = 0 from map_zero _]
              exact ⟨trivial, by ring⟩
            have he1 := hkill Q hpQ
            have he2 : u • Q - v • ((-cmIMap ℂ) Q) = 0 := by
              have hc := congr_arg conjE0Map he1
              rw [map_add, map_zero, map_zsmul, map_zsmul, hcQ, hccmQ, zsmul_neg] at hc
              rw [sub_eq_add_neg]; exact hc
            have h2u : (2 * u) • Q = 0 := by
              rw [two_mul, add_zsmul]
              exact (show u • Q + u • Q = (u • Q + v • ((-cmIMap ℂ) Q)) +
                (u • Q - v • ((-cmIMap ℂ) Q)) by abel).trans (by rw [he1, he2, add_zero])
            have h2v : (2 * v) • ((-cmIMap ℂ) Q) = 0 := by
              rw [two_mul, add_zsmul]
              exact (show v • ((-cmIMap ℂ) Q) + v • ((-cmIMap ℂ) Q) =
                (u • Q + v • ((-cmIMap ℂ) Q)) - (u • Q - v • ((-cmIMap ℂ) Q)) by abel).trans
                (by rw [he1, he2, sub_self])
            have hp_cmQ : p • ((-cmIMap ℂ) Q) = 0 := by
              rw [AddMonoidHom.neg_apply, ← natCast_zsmul, zsmul_neg, natCast_zsmul, ← map_nsmul, hpQ, map_zero, neg_zero]
            have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            exact ⟨(hpp.dvd_or_dvd (hord_kill (2 * u) Q hQ_ne hpQ h2u)).resolve_left hp_odd,
              (hpp.dvd_or_dvd (hord_kill (2 * v) _ hcmQ_ne hp_cmQ h2v)).resolve_left hp_odd⟩
        obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := hdvd
        have hp_ne : ((p : ℤ) : QGauss) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine ih k hk_lt hk_pos ⟨u', v', mul_left_cancel₀ hp_ne ?_⟩
        calc ((p : ℤ) : QGauss) * (((k : ℤ) : QGauss) * α)
            = ((m : ℤ) : QGauss) * α := by rw [← mul_assoc, hk]; push_cast; ring
          _ = (((p : ℤ) * u' : ℤ) : QGauss) + (((p : ℤ) * v' : ℤ) : QGauss) * iG := hrel
          _ = ((p : ℤ) : QGauss) * ((u' : QGauss) + (v' : QGauss) * iG) := by push_cast; ring
  exact hdesc m₀ hm₀_pos hclear

private lemma endSlope_E1_mem_Z2i (α : EllipticEnd curveE1) :
    ∃ a b : ℤ,
      eSl curveE1 isElliptic_E1 α = (a : QGauss) + ((2 * b : ℤ) : QGauss) * iG := by
  obtain ⟨u, v, huv⟩ := endSlope_E0_mem_Zi (conjIsog α)
  rw [endSlope_conjIsog] at huv
  have h4 : ((4 : ℤ) : QGauss) * eSl curveE1 isElliptic_E1 α =
      ((2 * u : ℤ) : QGauss) + (v : QGauss) * eSl curveE1 isElliptic_E1 cm2iEnd := by
    rw [endSlope_cm2iEnd]; push_cast; linear_combination 2 * huv
  have hrel := end_linear_rel curveE1 isElliptic_E1 α cm2iEnd 4 (2 * u) v h4 ℂ
  let q : ℝ := Real.sqrt (Real.sqrt 2)
  have hq2 : q ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have hq4 : q ^ 4 = 2 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]; exact Real.sq_sqrt (by norm_num)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let r₀ : ℝ := 1 + 2 * q ^ 2
  let s₄ : ℝ := 1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 3
  have hs4_gt : 5 < s₄ := by
    have hq2_gt : 1 < q ^ 2 := by nlinarith
    have hq_gt : 1 < q := by nlinarith
    have hq3_gt : 1 < q ^ 3 := by nlinarith
    dsimp [s₄]; linarith
  have hY2_pos : 0 < s₄ ^ 3 - 11 * s₄ - 14 := by nlinarith [sq_nonneg (s₄ - 5)]
  let Y₄ : ℝ := Real.sqrt (s₄ ^ 3 - 11 * s₄ - 14)
  have hY4_pos : 0 < Y₄ := Real.sqrt_pos.mpr hY2_pos
  have hY4_sq : Y₄ ^ 2 = s₄ ^ 3 - 11 * s₄ - 14 := Real.sq_sqrt hY2_pos.le
  have ha1_ax : (curveE1.toAffine.baseChange ℂ).a₁ = 0 ∧
      (curveE1.toAffine.baseChange ℂ).a₂ = 0 ∧
      (curveE1.toAffine.baseChange ℂ).a₃ = 0 ∧
      (curveE1.toAffine.baseChange ℂ).a₄ = -11 :=
    ⟨map_zero _, map_zero _, map_zero _,
      by change algebraMap QGauss ℂ (-11) = -11; rw [map_neg, map_ofNat]⟩
  have hE1_ns : ∀ x y : ℝ, y ^ 2 = x ^ 3 - 11 * x - 14 →
      (curveE1.toAffine.baseChange ℂ).Nonsingular (x : ℂ) (y : ℂ) := fun x y h =>
    ns_of_eq curveE1 isElliptic_E1 <| by
      rw [Affine.equation_iff]
      simp only [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curveE1, map_zero, map_neg, map_ofNat]
      have hC : (y : ℂ) ^ 2 = (x : ℂ) ^ 3 - 11 * (x : ℂ) - 14 := by exact_mod_cast h
      linear_combination hC
  have hns4 := hE1_ns s₄ Y₄ hY4_sq
  have hns_r0 := hE1_ns r₀ 0 (by dsimp [r₀]; linear_combination -(12 + 8 * q ^ 2) * hq4)
  have hns_m2 := hE1_ns (-2) 0 (by norm_num)
  let P₄ := Point.some (s₄ : ℂ) (Y₄ : ℂ) hns4
  let T₁ := Point.some (r₀ : ℂ) ((0 : ℝ) : ℂ) hns_r0
  let T₂ := Point.some ((-2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) hns_m2
  have h2P4 : P₄ + P₄ = T₁ := by
    have hy_ne : (Y₄ : ℂ) ≠ (curveE1.toAffine.baseChange ℂ).negY (s₄ : ℂ) (Y₄ : ℂ) := by
      simp only [Affine.negY]; rw [ha1_ax.1, ha1_ax.2.2.1, zero_mul, sub_zero, sub_zero]
      intro hk; have : Y₄ = -Y₄ := by exact_mod_cast hk
      linarith
    refine (Point.add_of_Y_ne hy_ne).trans ?_
    rw [Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy_ne]
    have hm : (3 * (s₄ : ℂ) ^ 2 + 2 * (curveE1.toAffine.baseChange ℂ).a₂ * (s₄ : ℂ) +
          (curveE1.toAffine.baseChange ℂ).a₄ -
          (curveE1.toAffine.baseChange ℂ).a₁ * (Y₄ : ℂ)) /
        ((Y₄ : ℂ) - (curveE1.toAffine.baseChange ℂ).negY (s₄ : ℂ) (Y₄ : ℂ)) =
        (((3 * s₄ ^ 2 - 11) / (2 * Y₄) : ℝ) : ℂ) := by
      simp only [Affine.negY, ha1_ax.1, ha1_ax.2.1, ha1_ax.2.2.1, ha1_ax.2.2.2]
      push_cast; ring
    rw [hm]
    have hax : (curveE1.toAffine.baseChange ℂ).addX (s₄ : ℂ) (s₄ : ℂ)
        (((3 * s₄ ^ 2 - 11) / (2 * Y₄) : ℝ) : ℂ) = (r₀ : ℂ) := by
      simp only [Affine.addX, ha1_ax.1, ha1_ax.2.1, zero_mul, add_zero, sub_zero]
      have hR : ((3 * s₄ ^ 2 - 11) / (2 * Y₄)) ^ 2 - s₄ - s₄ = r₀ := by
        field_simp [hY4_pos.ne']; rw [hY4_sq]; dsimp only [s₄, r₀]
        linear_combination (-176 - 192 * q - 320 * q ^ 2 - 320 * q ^ 3 - 208 * q ^ 4 -
          128 * q ^ 5 - 32 * q ^ 6 + 16 * q ^ 8) * hq4
      exact_mod_cast hR
    refine ⟨hax, ?_⟩
    simp only [Affine.addY, Affine.negAddY,
      Affine.negY, hax, ha1_ax.1, ha1_ax.2.2.1, zero_mul, sub_zero]
    have hR : -(((3 * s₄ ^ 2 - 11) / (2 * Y₄)) * (r₀ - s₄) + Y₄) = (0 : ℝ) := by
      field_simp [hY4_pos.ne']; rw [hY4_sq]; dsimp only [s₄, r₀]
      linear_combination -(24 + 8 * q + 16 * q ^ 2 - 8 * q ^ 5) * hq4
    exact_mod_cast hR
  have h2T1 : T₁ + T₁ = 0 :=
    Point.add_of_Y_eq rfl
      (by simp only [Affine.negY]; rw [ha1_ax.1, ha1_ax.2.2.1]; push_cast; ring)
  have h2T2 : T₂ + T₂ = 0 :=
    Point.add_of_Y_eq rfl
      (by simp only [Affine.negY]; rw [ha1_ax.1, ha1_ax.2.2.1]; push_cast; ring)
  have h4P4 : (4 : ℤ) • P₄ = 0 := by
    rw [show (4 : ℤ) = 2 * 2 from rfl, mul_zsmul, two_zsmul, two_zsmul, h2P4, h2T1]
  have hr0_ne_m2 : (r₀ : ℂ) ≠ ((-2 : ℝ) : ℂ) := fun hk => by
    have : r₀ = -2 := by exact_mod_cast hk
    dsimp [r₀] at this; nlinarith [sq_nonneg q]
  have hcmT1 : cm2iEnd.1 ℂ T₁ = T₂ := by
    change isogMap ℂ ((-cmIMap ℂ) (dualIsogMap ℂ T₁)) = T₂
    obtain ⟨hd, hed⟩ := dualIsogMap_of_ne ℂ hns_r0 (by push_cast at hr0_ne_m2; exact hr0_ne_m2)
    have hdx : ((r₀ : ℂ) + 1) ^ 2 / (4 * ((r₀ : ℂ) + 2)) = 1 := by
      have hR : (r₀ + 1) ^ 2 / (4 * (r₀ + 2)) = 1 := by
        have hpos : 0 < r₀ + 2 := by dsimp [r₀]; positivity
        field_simp [hpos.ne']; dsimp [r₀]; linear_combination 4 * hq4
      exact_mod_cast hR
    have hdy :
        ((0 : ℝ) : ℂ) * ((r₀ : ℂ) + 1) * ((r₀ : ℂ) + 3) / (8 * ((r₀ : ℂ) + 2) ^ 2) = 0 := by
      push_cast; ring
    have hd1 : (curveE0.toAffine.baseChange ℂ).Nonsingular 1 0 := hdx ▸ hdy ▸ hd
    rw [hed, show Point.some _ _ hd =
      Point.some 1 0 hd1 from by
        rw [Point.some.injEq]; exact ⟨hdx, hdy⟩]
    have hns_em1 : (curveE0.toAffine.baseChange ℂ).Nonsingular (-1) 0 := by
      simpa using curveE0_real_ns (x := -1) (y := 0) (by norm_num)
    rw [show (-cmIMap ℂ) (Point.some 1 0 hd1) =
      Point.some (-1) 0 hns_em1 from by
        rw [AddMonoidHom.neg_apply]
        dsimp only [cmIMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Point.neg_some, Point.some.injEq]
        refine ⟨rfl, ?_⟩
        simp only [Affine.negY]
        rw [show (curveE0.toAffine.baseChange ℂ).a₁ = 0 from map_zero _,
          show (curveE0.toAffine.baseChange ℂ).a₃ = 0 from map_zero _]; ring]
    obtain ⟨_, hei⟩ := isogMap_of_ne ℂ hns_em1 (by norm_num : (-1 : ℂ) ≠ 1)
    exact hei.trans (by rw [Point.some.injEq]; push_cast; norm_num)
  have heq0 : u • T₁ + v • cm2iEnd.1 ℂ P₄ = 0 := by
    have h := hrel P₄
    rw [← map_zsmul, h4P4, map_zero, mul_comm 2 u, mul_zsmul, two_zsmul, h2P4] at h
    exact h.symm
  have hmod2 : ∀ (n : ℤ) (T : (curveE1.toAffine.baseChange ℂ).Point),
      T + T = 0 → n • T = (n % 2) • T := fun n T hT => by
    conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
    rw [add_zsmul, mul_comm, mul_zsmul, two_zsmul, hT, zsmul_zero, zero_add]
  have hv_even : 2 ∣ v := by
    have h2 : v • T₂ = 0 := by
      have h0 := congr_arg (fun Q => Q + Q) heq0
      simp only [add_zero] at h0
      have h1 : u • T₁ + v • cm2iEnd.1 ℂ P₄ + (u • T₁ + v • cm2iEnd.1 ℂ P₄) =
          u • (T₁ + T₁) + v • cm2iEnd.1 ℂ (P₄ + P₄) := by
        rw [(cm2iEnd.1 ℂ).map_add, zsmul_add, zsmul_add]; abel
      rw [h1, h2T1, zsmul_zero, zero_add, h2P4, hcmT1] at h0; exact h0
    rw [hmod2 v T₂ h2T2] at h2
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv1
    · exact Int.dvd_of_emod_eq_zero hv0
    · rw [hv1, one_zsmul] at h2; exact nomatch h2
  obtain ⟨w, rfl⟩ := hv_even
  rw [mul_comm 2 w, mul_zsmul, two_zsmul, ← map_add, h2P4, hcmT1,
    hmod2 u T₁ h2T1, hmod2 w T₂ h2T2] at heq0
  have hsum_ne : T₁ + T₂ ≠ 0 := by
    rw [Point.add_of_X_ne hr0_ne_m2]
    exact fun hk => nomatch hk
  have huw : 2 ∣ u ∧ 2 ∣ w := by
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h1 | h1 <;>
    rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h2 | h2
    · exact ⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩
    · rw [h1, h2] at heq0; simp at heq0
    · rw [h1, h2] at heq0; simp at heq0
    · rw [h1, h2, one_zsmul, one_zsmul] at heq0; exact absurd heq0 hsum_ne
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := huw
  refine ⟨a, b, mul_left_cancel₀ (two_ne_zero (α := QGauss)) ?_⟩
  rw [huv]; push_cast; ring

private lemma endSlope_W_mem_Z2i (φ : EllipticEnd curveW) :
    ∃ a b : ℤ,
      eSl curveW isElliptic_W φ = (a : QGauss) + ((2 * b : ℤ) : QGauss) * iG := by
  rw [← endSlope_conjIsoW]; exact endSlope_E1_mem_Z2i (conjIsoW φ)

private lemma hasCoeffFormalEndMap_W : HasCoeffFormalEndMap curveW := fun φ => by
  obtain ⟨a, b, hab⟩ := endSlope_W_mem_Z2i φ
  let g := gaussFormalEndR a (2 * b)
  refine ⟨g, ?_⟩
  have hspec := (ex_ifs curveW isElliptic_W φ).choose_spec
  have hgK_end : IsFormalGroupEnd (FGL curveW)
      (pMp (cSub curveW).subtype g.1) := by
    have h2 := g.2
    refine ⟨by
      rw [← pCf0, PowerSeries.coeff_map,
        pCf0, h2.1, map_zero], ?_⟩
    have hm := congr_arg (mMp (cSub curveW).subtype) h2.2
    have hL := mp_pSb (cSub curveW).subtype
      (cc_fgl (cMod curveW)) g.1
    have hR := mp_mSb (cSub curveW).subtype
      (cc_sub0 (mCCX (0 : Fin 2)) h2.1)
      (cc_sub0 (mCCX (1 : Fin 2)) h2.1)
      (FGL (cMod curveW))
    rw [map_formalGroupLaw] at hL hR
    refine (hL.symm.trans (hm.trans hR)).trans
      (congr_arg (fun v => mSb v (FGL curveW)) ?_)
    funext j; fin_cases j <;>
      exact (mp_pSb (cSub curveW).subtype (mCCX _) g.1).trans
        (by rw [MvPowerSeries.map_X]; rfl)
  have heq : (ex_ifs curveW isElliptic_W φ).choose =
      pMp (cSub curveW).subtype g.1 :=
    fge_eq_cf1 curveW
      hspec.1 hgK_end (hab.trans (coeff_one_gaussFormalEndR a (2 * b)).symm)
  exact heq ▸ hspec

theorem not_question1 : ¬ Question1 := fun hq1 => by
  have hbij := hq1 QGauss curveW isElliptic_W hasCoeffFormalEndMap_W
  obtain ⟨φ, hφ⟩ := hbij.2 extraEndR
  have hind : IsInducedFormalSeries curveW φ
      (pMp (cSub curveW).subtype extraEndR.1) :=
    hφ ▸ Classical.choose_spec (hasCoeffFormalEndMap_W φ)
  have hsl : eSl curveW isElliptic_W φ = iG :=
    (esl_of_ind curveW isElliptic_W hind).trans coeff_one_extraEndR
  obtain ⟨a, b, hab⟩ := endSlope_W_mem_Z2i φ
  have him := congr_arg QGauss.im (hsl.symm.trans hab)
  have h1 : (1 : ℚ) = ((2 * b : ℤ) : ℚ) := by
    have hzi : ∀ z : ℤ, (z : QGauss).im = 0 := fun z => (qgauss_intCast z).2
    have hzr : ∀ z : ℤ, (z : QGauss).re = (z : ℚ) := fun z => (qgauss_intCast z).1
    have him' : (iG : QGauss).im = (a : QGauss).im +
        (((2 * b : ℤ) : QGauss).re * iG.im + ((2 * b : ℤ) : QGauss).im * iG.re) := him
    simp only [hzi, hzr, iG] at him'; linarith
  have h2 : (1 : ℤ) = 2 * b := by exact_mod_cast h1
  omega

end Mo344163Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344163.main) :=
  fun h => Mo344163Proof.not_question1 h.1
