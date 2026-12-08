import OMAStatements.S_mo_390834
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace

open NumberField IsDedekindDomain Polynomial Filter Topology
open scoped TensorProduct

noncomputable section

namespace Mo390834Proof

open OMA.S_mo_390834

/-! ### Section 1. The quadratic field `QI = Q(i)` and Gaussian algebra `RI R = R[i]` -/

structure QI where
  re : ℚ
  im : ℚ

lemma QI.ext {z w : QI} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

instance : CommRing QI where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add z w := ⟨z.re + w.re, z.im + w.im⟩
  neg z := ⟨-z.re, -z.im⟩
  sub z w := ⟨z.re - w.re, z.im - w.im⟩
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
  nsmul n z := ⟨n • z.re, n • z.im⟩
  zsmul n z := ⟨n • z.re, n • z.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc _ _ _ := QI.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := QI.ext (zero_add _) (zero_add _)
  add_zero _ := QI.ext (add_zero _) (add_zero _)
  add_comm _ _ := QI.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := QI.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := QI.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := QI.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n z := QI.ext (succ_nsmul z.re n) (succ_nsmul z.im n)
  zsmul_zero' _ := QI.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n z := QI.ext (SubNegMonoid.zsmul_succ' n z.re) (SubNegMonoid.zsmul_succ' n z.im)
  zsmul_neg' n z := QI.ext (SubNegMonoid.zsmul_neg' n z.re) (SubNegMonoid.zsmul_neg' n z.im)
  natCast_zero := QI.ext Rat.cast_zero rfl
  natCast_succ n := QI.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat _ := QI.ext rfl rfl
  intCast_negSucc _ := QI.ext rfl neg_zero.symm
  mul_assoc a b c := QI.ext
    (show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) by ring)
    (show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) by ring)
  one_mul a := QI.ext (show 1 * a.re - 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re = a.im by ring)
  mul_one a := QI.ext (show a.re * 1 - a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 = a.im by ring)
  mul_comm a b := QI.ext (show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re by ring)
  left_distrib a b c := QI.ext
    (show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) by ring)
  right_distrib a b c := QI.ext
    (show (a.re + b.re) * c.re - (a.im + b.im) * c.im =
      (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re) by ring)
  zero_mul a := QI.ext (show 0 * a.re - 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re = 0 by ring)
  mul_zero a := QI.ext (show a.re * 0 - a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 = 0 by ring)

@[simp] lemma QI.zero_re : (0 : QI).re = 0 := rfl
@[simp] lemma QI.zero_im : (0 : QI).im = 0 := rfl
@[simp] lemma QI.one_re : (1 : QI).re = 1 := rfl
@[simp] lemma QI.one_im : (1 : QI).im = 0 := rfl
@[simp] lemma QI.add_re (z w : QI) : (z + w).re = z.re + w.re := rfl
@[simp] lemma QI.add_im (z w : QI) : (z + w).im = z.im + w.im := rfl
@[simp] lemma QI.neg_re (z : QI) : (-z).re = -z.re := rfl
@[simp] lemma QI.neg_im (z : QI) : (-z).im = -z.im := rfl
@[simp] lemma QI.sub_re (z w : QI) : (z - w).re = z.re - w.re := rfl
@[simp] lemma QI.sub_im (z w : QI) : (z - w).im = z.im - w.im := rfl
@[simp] lemma QI.mul_re (z w : QI) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma QI.mul_im (z w : QI) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma QI.natCast_re (n : ℕ) : (n : QI).re = n := rfl
@[simp] lemma QI.natCast_im (n : ℕ) : (n : QI).im = 0 := rfl
@[simp] lemma QI.intCast_re (n : ℤ) : (n : QI).re = n := rfl
@[simp] lemma QI.intCast_im (n : ℤ) : (n : QI).im = 0 := rfl

lemma QI.normSq_pos {z : QI} (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra h
  push Not at h
  have hr : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hi : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz (QI.ext hr hi)

lemma QI.eq_zero_of_normSq {z : QI} (h : z.re ^ 2 + z.im ^ 2 = 0) : z = 0 := by
  by_contra hz
  linarith [QI.normSq_pos hz]

noncomputable instance : Field QI where
  inv z := ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QI.re h)⟩
  mul_inv_cancel z hz := by
    have hpos : z.re ^ 2 + z.im ^ 2 ≠ 0 := ne_of_gt (QI.normSq_pos hz)
    refine QI.ext ?_ ?_
    · change z.re * (z.re / (z.re ^ 2 + z.im ^ 2)) -
        z.im * (-z.im / (z.re ^ 2 + z.im ^ 2)) = 1
      field_simp; ring
    · change z.re * (-z.im / (z.re ^ 2 + z.im ^ 2)) +
        z.im * (z.re / (z.re ^ 2 + z.im ^ 2)) = 0
      field_simp; ring
  inv_zero := QI.ext (by simp) (by simp)
  nnqsmul := _
  qsmul := _

instance : CharZero QI where
  cast_injective m n h := by
    have := congrArg QI.re h
    exact Nat.cast_injective this

@[simp] lemma QI.ratCast_re (q : ℚ) : (q : QI).re = q := by
  have hmul : (q : QI) * (q.den : QI) = (q.num : QI) := by
    rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
  have hre := congrArg QI.re hmul
  simp only [QI.mul_re, QI.natCast_re, QI.natCast_im, mul_zero, sub_zero, QI.intCast_re] at hre
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  exact eq_div_iff hd |>.mpr hre |>.trans q.num_div_den

@[simp] lemma QI.ratCast_im (q : ℚ) : (q : QI).im = 0 := by
  have hmul : (q : QI) * (q.den : QI) = (q.num : QI) := by
    rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
  have him := congrArg QI.im hmul
  simp only [QI.mul_im, QI.natCast_re, QI.natCast_im, mul_zero, zero_add, QI.intCast_im] at him
  exact (mul_eq_zero.mp him).resolve_right (Nat.cast_ne_zero.mpr q.den_nz)

@[simp] lemma QI.algebraMap_re (q : ℚ) : (algebraMap ℚ QI q).re = q := QI.ratCast_re q
@[simp] lemma QI.algebraMap_im (q : ℚ) : (algebraMap ℚ QI q).im = 0 := QI.ratCast_im q
@[simp] lemma QI.qsmul_re (q : ℚ) (z : QI) : (q • z).re = q * z.re := by
  rw [Algebra.smul_def]; simp
@[simp] lemma QI.qsmul_im (q : ℚ) (z : QI) : (q • z).im = q * z.im := by
  rw [Algebra.smul_def]; simp

def qiLinearEquiv : QI ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv z := QI.ext rfl rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp

lemma finrank_QI : Module.finrank ℚ QI = 2 := by
  rw [qiLinearEquiv.finrank_eq, Module.finrank_fin_fun]

instance instFiniteDimensionalQI : FiniteDimensional ℚ QI :=
  Module.Finite.equiv qiLinearEquiv.symm

instance : NumberField QI where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalQI

def conjQI : QI ≃ₐ[ℚ] QI where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := QI.ext rfl (neg_neg z.im)
  right_inv z := QI.ext rfl (neg_neg z.im)
  map_mul' _ _ := QI.ext (by simp) (by simp; ring)
  map_add' _ _ := QI.ext (by simp) (by simp [add_comm])
  commutes' q := QI.ext (by simp) (by simp)

lemma conjQI_ne_refl : conjQI ≠ AlgEquiv.refl := by
  intro h
  have := congrArg QI.im (AlgEquiv.congr_fun h ⟨0, 1⟩)
  change (-1 : ℚ) = 1 at this
  norm_num at this

@[simp] lemma conjQI_re (z : QI) : (conjQI z).re = z.re := rfl
@[simp] lemma conjQI_im (z : QI) : (conjQI z).im = -z.im := rfl
@[simp] lemma conjQI_conjQI (z : QI) : conjQI (conjQI z) = z := QI.ext rfl (neg_neg z.im)
@[simp] lemma conjQI_zero : conjQI 0 = 0 := map_zero conjQI
@[simp] lemma conjQI_one : conjQI 1 = 1 := map_one conjQI
@[simp] lemma conjQI_neg (z : QI) : conjQI (-z) = -conjQI z := map_neg conjQI z

/-- The Gaussian ring `R[i] = R × R` over a commutative ring `R`. -/
structure RI (R : Type*) where
  re : R
  im : R

lemma RI.ext {R : Type*} {z w : RI R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

instance {R : Type*} [CommRing R] : CommRing (RI R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add z w := ⟨z.re + w.re, z.im + w.im⟩
  neg z := ⟨-z.re, -z.im⟩
  sub z w := ⟨z.re - w.re, z.im - w.im⟩
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
  nsmul n z := ⟨n • z.re, n • z.im⟩
  zsmul n z := ⟨n • z.re, n • z.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc _ _ _ := RI.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := RI.ext (zero_add _) (zero_add _)
  add_zero _ := RI.ext (add_zero _) (add_zero _)
  add_comm _ _ := RI.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := RI.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := RI.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := RI.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n z := RI.ext (succ_nsmul z.re n) (succ_nsmul z.im n)
  zsmul_zero' _ := RI.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n z := RI.ext (SubNegMonoid.zsmul_succ' n z.re) (SubNegMonoid.zsmul_succ' n z.im)
  zsmul_neg' n z := RI.ext (SubNegMonoid.zsmul_neg' n z.re) (SubNegMonoid.zsmul_neg' n z.im)
  natCast_zero := RI.ext Nat.cast_zero rfl
  natCast_succ n := RI.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := RI.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := RI.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := RI.ext
    (show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) by ring)
    (show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) by ring)
  one_mul a := RI.ext (show 1 * a.re - 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re = a.im by ring)
  mul_one a := RI.ext (show a.re * 1 - a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 = a.im by ring)
  mul_comm a b := RI.ext (show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re by ring)
  left_distrib a b c := RI.ext
    (show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) by ring)
  right_distrib a b c := RI.ext
    (show (a.re + b.re) * c.re - (a.im + b.im) * c.im =
      (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re) by ring)
  zero_mul a := RI.ext (show 0 * a.re - 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re = 0 by ring)
  mul_zero a := RI.ext (show a.re * 0 - a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 = 0 by ring)

@[simp] lemma RI.zero_re {R : Type*} [CommRing R] : (0 : RI R).re = 0 := rfl
@[simp] lemma RI.zero_im {R : Type*} [CommRing R] : (0 : RI R).im = 0 := rfl
@[simp] lemma RI.one_re {R : Type*} [CommRing R] : (1 : RI R).re = 1 := rfl
@[simp] lemma RI.one_im {R : Type*} [CommRing R] : (1 : RI R).im = 0 := rfl
@[simp] lemma RI.add_re {R : Type*} [CommRing R] (z w : RI R) : (z + w).re = z.re + w.re := rfl
@[simp] lemma RI.add_im {R : Type*} [CommRing R] (z w : RI R) : (z + w).im = z.im + w.im := rfl
@[simp] lemma RI.neg_re {R : Type*} [CommRing R] (z : RI R) : (-z).re = -z.re := rfl
@[simp] lemma RI.neg_im {R : Type*} [CommRing R] (z : RI R) : (-z).im = -z.im := rfl
@[simp] lemma RI.sub_re {R : Type*} [CommRing R] (z w : RI R) : (z - w).re = z.re - w.re := rfl
@[simp] lemma RI.sub_im {R : Type*} [CommRing R] (z w : RI R) : (z - w).im = z.im - w.im := rfl
@[simp] lemma RI.mul_re {R : Type*} [CommRing R] (z w : RI R) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma RI.mul_im {R : Type*} [CommRing R] (z w : RI R) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl

instance {R : Type*} [CommRing R] : Algebra R (RI R) := RingHom.toAlgebra
  { toFun := fun r => ⟨r, 0⟩
    map_one' := rfl
    map_mul' := fun _ _ => RI.ext (by simp) (by simp)
    map_zero' := rfl
    map_add' := fun _ _ => RI.ext (by simp) (by simp) }

@[simp] lemma RI.smul_re {R : Type*} [CommRing R] (r : R) (z : RI R) : (r • z).re = r * z.re := by
  rw [Algebra.smul_def]; change r * z.re - 0 * z.im = r * z.re; ring
@[simp] lemma RI.smul_im {R : Type*} [CommRing R] (r : R) (z : RI R) : (r • z).im = r * z.im := by
  rw [Algebra.smul_def]; change r * z.im + 0 * z.re = r * z.im; ring

instance {R : Type*} [CommRing R] [Algebra ℚ R] : Algebra ℚ (RI R) :=
  RingHom.toAlgebra ((algebraMap R (RI R)).comp (algebraMap ℚ R))

instance {R : Type*} [CommRing R] [Algebra ℚ R] : IsScalarTower ℚ R (RI R) :=
  IsScalarTower.of_algebraMap_eq' rfl

@[simp] lemma RI.qsmul_re {R : Type*} [CommRing R] [Algebra ℚ R] (q : ℚ) (z : RI R) :
    (q • z).re = algebraMap ℚ R q * z.re := by
  rw [← IsScalarTower.algebraMap_smul R q z, RI.smul_re]

@[simp] lemma RI.qsmul_im {R : Type*} [CommRing R] [Algebra ℚ R] (q : ℚ) (z : RI R) :
    (q • z).im = algebraMap ℚ R q * z.im := by
  rw [← IsScalarTower.algebraMap_smul R q z, RI.smul_im]

def conjRI {R : Type*} [CommRing R] : RI R →+* RI R where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := RI.ext rfl neg_zero
  map_mul' _ _ := RI.ext (by simp) (by simp; ring)
  map_zero' := RI.ext rfl neg_zero
  map_add' _ _ := RI.ext (by simp) (by simp [add_comm])

@[simp] lemma conjRI_re {R : Type*} [CommRing R] (z : RI R) : (conjRI z).re = z.re := rfl
@[simp] lemma conjRI_im {R : Type*} [CommRing R] (z : RI R) : (conjRI z).im = -z.im := rfl
@[simp] lemma conjRI_conjRI {R : Type*} [CommRing R] (z : RI R) : conjRI (conjRI z) = z :=
  RI.ext rfl (neg_neg z.im)
@[simp] lemma conjRI_zero {R : Type*} [CommRing R] : conjRI (0 : RI R) = 0 := map_zero conjRI
@[simp] lemma conjRI_one {R : Type*} [CommRing R] : conjRI (1 : RI R) = 1 := map_one conjRI
@[simp] lemma conjRI_neg {R : Type*} [CommRing R] (z : RI R) : conjRI (-z) = -conjRI z := map_neg conjRI z

def qiToRI (R : Type*) [CommRing R] [Algebra ℚ R] : QI →+* RI R where
  toFun z := ⟨algebraMap ℚ R z.re, algebraMap ℚ R z.im⟩
  map_one' := RI.ext (map_one _) (map_zero _)
  map_mul' z w := RI.ext (by simp [map_sub, map_mul]) (by simp [map_add, map_mul])
  map_zero' := RI.ext (map_zero _) (map_zero _)
  map_add' z w := RI.ext (by simp [map_add]) (by simp [map_add])

@[simp] lemma qiToRI_re {R : Type*} [CommRing R] [Algebra ℚ R] (z : QI) :
    (qiToRI R z).re = algebraMap ℚ R z.re := rfl
@[simp] lemma qiToRI_im {R : Type*} [CommRing R] [Algebra ℚ R] (z : QI) :
    (qiToRI R z).im = algebraMap ℚ R z.im := rfl
@[simp] lemma RI.natCast_re {R : Type*} [CommRing R] (n : ℕ) : (n : RI R).re = n := rfl
@[simp] lemma RI.natCast_im {R : Type*} [CommRing R] (n : ℕ) : (n : RI R).im = 0 := rfl
@[simp] lemma RI.intCast_re {R : Type*} [CommRing R] (n : ℤ) : (n : RI R).re = n := rfl
@[simp] lemma RI.intCast_im {R : Type*} [CommRing R] (n : ℤ) : (n : RI R).im = 0 := rfl
@[simp] lemma RI.algebraMap_re {R : Type*} [CommRing R] (r : R) :
    (algebraMap R (RI R) r).re = r := rfl
@[simp] lemma RI.algebraMap_im {R : Type*} [CommRing R] (r : R) :
    (algebraMap R (RI R) r).im = 0 := rfl
@[simp] lemma conjRI_qiToRI {R : Type*} [CommRing R] [Algebra ℚ R] (z : QI) :
    conjRI (qiToRI R z) = qiToRI R (conjQI z) :=
  RI.ext rfl (map_neg (algebraMap ℚ R) z.im).symm

def RI.mapRingHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : RI R →+* RI S where
  toFun z := ⟨φ z.re, φ z.im⟩
  map_one' := RI.ext (map_one φ) (map_zero φ)
  map_mul' _ _ := RI.ext (by simp) (by simp)
  map_zero' := RI.ext (map_zero φ) (map_zero φ)
  map_add' _ _ := RI.ext (by simp) (by simp)

@[simp] lemma RI.mapRingHom_re {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (z : RI R) : (RI.mapRingHom φ z).re = φ z.re := rfl
@[simp] lemma RI.mapRingHom_im {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (z : RI R) : (RI.mapRingHom φ z).im = φ z.im := rfl
@[simp] lemma RI.mapRingHom_conj {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (z : RI R) : RI.mapRingHom φ (conjRI z) = conjRI (RI.mapRingHom φ z) :=
  RI.ext rfl (map_neg φ z.im)

@[simp] lemma RI.mapRingHom_qiToRI {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (z : QI) :
    RI.mapRingHom φ.toRingHom (qiToRI R z) = qiToRI S z :=
  RI.ext (φ.commutes z.re) (φ.commutes z.im)

instance {R : Type*} [TopologicalSpace R] : TopologicalSpace (RI R) :=
  TopologicalSpace.induced (fun z : RI R => (z.re, z.im)) instTopologicalSpaceProd

def RI.prodEquiv (R : Type*) [CommRing R] : RI R ≃ₗ[R] R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := RI.ext rfl rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r w := Prod.ext (RI.smul_re r w) (RI.smul_im r w)

lemma RI.continuous_iff {X R : Type*} [TopologicalSpace X] [TopologicalSpace R] {f : X → RI R} :
    Continuous f ↔ Continuous (fun x => (f x).re) ∧ Continuous (fun x => (f x).im) := by
  rw [continuous_induced_rng, continuous_prodMk]; rfl

lemma RI.continuous_re {R : Type*} [TopologicalSpace R] : Continuous (RI.re : RI R → R) :=
  (RI.continuous_iff.mp continuous_id).1

lemma RI.continuous_im {R : Type*} [TopologicalSpace R] : Continuous (RI.im : RI R → R) :=
  (RI.continuous_iff.mp continuous_id).2

instance {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing (RI R) where
  continuous_add := RI.continuous_iff.mpr
    ⟨(RI.continuous_re.comp continuous_fst).add (RI.continuous_re.comp continuous_snd),
     (RI.continuous_im.comp continuous_fst).add (RI.continuous_im.comp continuous_snd)⟩
  continuous_mul := RI.continuous_iff.mpr
    ⟨((RI.continuous_re.comp continuous_fst).mul (RI.continuous_re.comp continuous_snd)).sub
      ((RI.continuous_im.comp continuous_fst).mul (RI.continuous_im.comp continuous_snd)),
     ((RI.continuous_re.comp continuous_fst).mul (RI.continuous_im.comp continuous_snd)).add
      ((RI.continuous_im.comp continuous_fst).mul (RI.continuous_re.comp continuous_snd))⟩
  continuous_neg := RI.continuous_iff.mpr ⟨RI.continuous_re.neg, RI.continuous_im.neg⟩

instance {R : Type*} [TopologicalSpace R] [T2Space R] : T2Space (RI R) :=
  T2Space.of_injective_continuous (fun _ _ h => RI.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    continuous_induced_dom

lemma continuous_conjRI {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (conjRI : RI R → RI R) :=
  RI.continuous_iff.mpr ⟨RI.continuous_re, RI.continuous_im.neg⟩

lemma RI.continuous_mapRingHom {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] {φ : R →+* S} (hφ : Continuous φ) :
    Continuous (RI.mapRingHom φ) :=
  RI.continuous_iff.mpr ⟨hφ.comp RI.continuous_re, hφ.comp RI.continuous_im⟩

instance {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsModuleTopology R (RI R) :=
  IsModuleTopology.iso
    { toLinearEquiv := (RI.prodEquiv R).symm
      continuous_toFun := RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩
      continuous_invFun := continuous_induced_dom }

noncomputable def tensorQIEquiv (R : Type*) [CommRing R] [Algebra ℚ R] :
    (R ⊗[ℚ] QI) ≃ₗ[R] RI R where
  toFun := LinearMap.liftBaseChange R
    { toFun := qiToRI R
      map_add' := map_add (qiToRI R)
      map_smul' := fun q z => RI.ext (by simp) (by simp) }
  invFun w := w.re ⊗ₜ[ℚ] (⟨1, 0⟩ : QI) + w.im ⊗ₜ[ℚ] (⟨0, 1⟩ : QI)
  left_inv x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r z =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        RI.smul_re, RI.smul_im]
      change (r * algebraMap ℚ R z.re) ⊗ₜ[ℚ] (⟨1, 0⟩ : QI) +
        (r * algebraMap ℚ R z.im) ⊗ₜ[ℚ] (⟨0, 1⟩ : QI) = r ⊗ₜ[ℚ] z
      have h1 : (r * algebraMap ℚ R z.re) ⊗ₜ[ℚ] (⟨1, 0⟩ : QI) = r ⊗ₜ[ℚ] (z.re • (⟨1, 0⟩ : QI)) := by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      have h2 : (r * algebraMap ℚ R z.im) ⊗ₜ[ℚ] (⟨0, 1⟩ : QI) = r ⊗ₜ[ℚ] (z.im • (⟨0, 1⟩ : QI)) := by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [h1, h2, ← TensorProduct.tmul_add]
      congr 1
      exact QI.ext (by simp) (by simp)
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add, RI.add_re, RI.add_im, TensorProduct.add_tmul]
      abel
  right_inv w := RI.ext (by simp) (by simp)
  map_add' := map_add _
  map_smul' := map_smul _

@[simp] lemma tensorQIEquiv_tmul (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) (z : QI) :
    tensorQIEquiv R (r ⊗ₜ[ℚ] z) = r • qiToRI R z := by
  simp [tensorQIEquiv]

/-! ### Section 2. Hermitian spaces `(V, B)`, `(V', B')` and unitary matrix models -/

@[simp] lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

abbrev V3 := Fin 3 → QI

def formB : V3 →ₗ[QI] V3 →ₛₗ[conjQI.toRingHom] QI where
  toFun u :=
    { toFun := fun v => u 0 * conjQI (v 0) - u 1 * conjQI (v 1) - u 2 * conjQI (v 2)
      map_add' := fun v w => by simp [map_add]; ring
      map_smul' := fun a v => by simp [map_mul]; ring }
  map_add' u v := LinearMap.ext fun w => by
    change (u 0 + v 0) * conjQI (w 0) - (u 1 + v 1) * conjQI (w 1) - (u 2 + v 2) * conjQI (w 2) =
      (u 0 * conjQI (w 0) - u 1 * conjQI (w 1) - u 2 * conjQI (w 2)) +
      (v 0 * conjQI (w 0) - v 1 * conjQI (w 1) - v 2 * conjQI (w 2))
    ring
  map_smul' a u := LinearMap.ext fun w => by
    change (a * u 0) * conjQI (w 0) - (a * u 1) * conjQI (w 1) - (a * u 2) * conjQI (w 2) =
      a * (u 0 * conjQI (w 0) - u 1 * conjQI (w 1) - u 2 * conjQI (w 2))
    ring

@[simp] lemma formB_apply (u v : V3) :
    formB u v = u 0 * conjQI (v 0) - u 1 * conjQI (v 1) - u 2 * conjQI (v 2) := rfl

lemma formB_conj_symm (u v : V3) : formB v u = conjQI (formB u v) := by
  simp only [formB_apply, map_sub, map_mul, conjQI_conjQI]; ring

lemma isHermitian_formB : IsHermitianSpace formB := by
  refine ⟨formB_conj_symm, ⟨fun u hu => ?_, fun v hv => ?_⟩⟩
  · have h0 := hu ![1, 0, 0]
    have h1 := hu ![0, 1, 0]
    have h2 := hu ![0, 0, 1]
    simp only [formB_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
      conjQI_one, conjQI_zero, mul_one, mul_zero,
      sub_zero, zero_sub, neg_eq_zero] at h0 h1 h2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · have h0 := congrArg conjQI (hv ![1, 0, 0])
    have h1 := congrArg conjQI (hv ![0, 1, 0])
    have h2 := congrArg conjQI (hv ![0, 0, 1])
    simp only [formB_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
      one_mul, zero_mul, sub_zero, zero_sub,
      conjQI_neg, conjQI_conjQI, conjQI_zero, neg_eq_zero] at h0 h1 h2
    ext i; fin_cases i <;> simp [h0, h1, h2]

def vecE : V3 := ![1, 0, 0]

lemma formB_vecE : formB vecE vecE = 1 := by rw [formB_apply]; simp [vecE]

abbrev Vprime : Submodule QI V3 := orthSubmodule formB (Submodule.span QI {vecE})
abbrev formB' : Vprime →ₗ[QI] Vprime →ₛₗ[conjQI.toRingHom] QI := formB.domRestrict₁₂ Vprime Vprime

lemma mem_orthSubmodule_iff {W : Type*} [AddCommGroup W] [Module ℚ W] [Module QI W]
    [IsScalarTower ℚ QI W] (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (U : Submodule QI W) (v : W) :
    v ∈ orthSubmodule H U ↔ ∀ u ∈ U, H v u = 0 := by
  simp only [orthSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]

lemma mem_Vprime_iff (v : V3) : v ∈ Vprime ↔ v 0 = 0 := by
  rw [mem_orthSubmodule_iff]
  constructor
  · intro h
    have h0 := h vecE (Submodule.subset_span rfl)
    rw [formB_apply] at h0; simpa [vecE] using h0
  · intro hv0 u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, rfl⟩
    rw [formB_apply]; simp [vecE, hv0]

def vprimeEquiv : Vprime ≃ₗ[QI] (Fin 2 → QI) where
  toFun w := ![w.1 1, w.1 2]
  invFun f := ⟨![0, f 0, f 1], (mem_Vprime_iff _).mpr rfl⟩
  left_inv w := by
    apply Subtype.ext; ext i
    have hw0 : w.1 0 = 0 := (mem_Vprime_iff w.1).mp w.2
    fin_cases i <;> simp [hw0]
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Hermitian transpose over `RI R`. -/
def conjTrans {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) (RI R)) :
    Matrix (Fin n) (Fin n) (RI R) :=
  Matrix.of fun j k => conjRI (M k j)

@[simp] lemma conjTrans_apply {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (RI R)) (j k : Fin n) :
    conjTrans M j k = conjRI (M k j) := rfl

lemma conjTrans_one {n : ℕ} {R : Type*} [CommRing R] :
    conjTrans (1 : Matrix (Fin n) (Fin n) (RI R)) = 1 := by
  ext j k
  by_cases h : j = k <;> simp [h, Matrix.one_apply, eq_comm]

lemma conjTrans_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) (RI R)) :
    conjTrans (A * B) = conjTrans B * conjTrans A := by
  ext j k
  simp [Matrix.mul_apply, map_sum, map_mul, mul_comm]

@[simp] lemma conjTrans_conjTrans {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (RI R)) : conjTrans (conjTrans M) = M := by
  ext j k; simp

def etaSign {n : ℕ} {R : Type*} [CommRing R] (ε : Fin n → R) :
    Matrix (Fin n) (Fin n) (RI R) :=
  Matrix.diagonal fun j => (⟨ε j, 0⟩ : RI R)

lemma etaSign_sq {n : ℕ} {R : Type*} [CommRing R] (ε : Fin n → R)
    (hε : ∀ j, ε j * ε j = 1) : etaSign ε * etaSign ε = 1 := by
  rw [etaSign, Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases h : j = k
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact RI.ext (by simp [hε j]) (by simp)
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma conjTrans_etaSign {n : ℕ} {R : Type*} [CommRing R] (ε : Fin n → R) :
    conjTrans (etaSign ε) = etaSign ε := by
  ext j k
  by_cases h : j = k
  · subst h; simp [etaSign]; exact RI.ext rfl neg_zero
  · simp [etaSign, Matrix.diagonal_apply_ne, h, Ne.symm h]

/-- Unitary matrix group of signature `ε` (with `ε j ^ 2 = 1`) over `RI R`. -/
def MatU (n : ℕ) (ε : Fin n → ℤ) (R : Type*) [CommRing R] : Type _ :=
  {M : Matrix (Fin n) (Fin n) (RI R) //
    conjTrans M * etaSign (fun j => (ε j : R)) * M = etaSign (fun j => (ε j : R)) ∧
    M * etaSign (fun j => (ε j : R)) * conjTrans M = etaSign (fun j => (ε j : R))}

def matUInv {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (RI R)) : Matrix (Fin n) (Fin n) (RI R) :=
  etaSign (fun j => (ε j : R)) * conjTrans M * etaSign (fun j => (ε j : R))

lemma matU_inv_mul {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R]
    (hε : ∀ j, ε j * ε j = 1) (g : MatU n ε R) :
    matUInv (ε := ε) g.1 * g.1 = 1 := by
  set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
  have hs : E * E = 1 := etaSign_sq _ fun j => by rw [← Int.cast_mul, hε j, Int.cast_one]
  change E * conjTrans g.1 * E * g.1 = 1
  have h1 : E * conjTrans g.1 * E * g.1 = E * (conjTrans g.1 * E * g.1) := by
    simp only [mul_assoc]
  rw [h1, g.2.1, hs]

lemma matU_mul_inv {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R]
    (hε : ∀ j, ε j * ε j = 1) (g : MatU n ε R) :
    g.1 * matUInv (ε := ε) g.1 = 1 := by
  set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
  have hs : E * E = 1 := etaSign_sq _ fun j => by rw [← Int.cast_mul, hε j, Int.cast_one]
  change g.1 * (E * conjTrans g.1 * E) = 1
  have h1 : g.1 * (E * conjTrans g.1 * E) = (g.1 * E * conjTrans g.1) * E := by
    simp only [mul_assoc]
  rw [h1, g.2.2, hs]

lemma matU_of_left_right {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R]
    (hε : ∀ j, ε j * ε j = 1) {M N : Matrix (Fin n) (Fin n) (RI R)}
    (hMN : M * N = 1) (hM : conjTrans M * etaSign (fun j => (ε j : R)) * M =
      etaSign (fun j => (ε j : R))) :
    M * etaSign (fun j => (ε j : R)) * conjTrans M = etaSign (fun j => (ε j : R)) := by
  set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
  have hs : E * E = 1 := etaSign_sq _ fun j => by rw [← Int.cast_mul, hε j, Int.cast_one]
  have hinv : (E * conjTrans M * E) * M = 1 := by
    have : E * conjTrans M * E * M = E * (conjTrans M * E * M) := by simp only [mul_assoc]
    rw [this, hM, hs]
  have hN : N = E * conjTrans M * E := by
    calc N = 1 * N := (one_mul N).symm
      _ = ((E * conjTrans M * E) * M) * N := by rw [hinv]
      _ = (E * conjTrans M * E) * (M * N) := by rw [mul_assoc]
      _ = E * conjTrans M * E := by rw [hMN, mul_one]
  rw [hN] at hMN
  calc M * E * conjTrans M = M * E * conjTrans M * (E * E) := by rw [hs, mul_one]
    _ = (M * (E * conjTrans M * E)) * E := by simp only [mul_assoc]
    _ = E := by rw [hMN, one_mul]

def eps2 : Fin 2 → ℤ := ![-1, -1]
def eps3 : Fin 3 → ℤ := ![1, -1, -1]

lemma eps2_sq (j : Fin 2) : eps2 j * eps2 j = 1 := by fin_cases j <;> rfl
lemma eps3_sq (j : Fin 3) : eps3 j * eps3 j = 1 := by fin_cases j <;> rfl

abbrev MatU2 (R : Type*) [CommRing R] := MatU 2 eps2 R
abbrev MatU3 (R : Type*) [CommRing R] := MatU 3 eps3 R

class UnitSign {n : ℕ} (ε : Fin n → ℤ) : Prop where
  sq_one : ∀ j : Fin n, ε j * ε j = 1

instance : UnitSign eps2 := ⟨eps2_sq⟩
instance : UnitSign eps3 := ⟨eps3_sq⟩

instance instGroupMatU {n : ℕ} {ε : Fin n → ℤ} [hεs : UnitSign ε]
    {R : Type*} [CommRing R] : Group (MatU n ε R) where
  one := ⟨1, by simp [conjTrans_one], by simp [conjTrans_one]⟩
  mul a b := ⟨a.1 * b.1,
    by
      set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
      have h1 : conjTrans (a.1 * b.1) * E * (a.1 * b.1) =
          conjTrans b.1 * (conjTrans a.1 * E * a.1) * b.1 := by
        simp only [conjTrans_mul, mul_assoc]
      rw [h1, a.2.1, b.2.1],
    by
      set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
      have h1 : a.1 * b.1 * E * conjTrans (a.1 * b.1) =
          a.1 * (b.1 * E * conjTrans b.1) * conjTrans a.1 := by
        simp only [conjTrans_mul, mul_assoc]
      rw [h1, b.2.2, a.2.2]⟩
  inv a := ⟨matUInv (ε := ε) a.1,
    by
      set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
      have hs : E * E = 1 := etaSign_sq _ fun j => by
        rw [← Int.cast_mul, hεs.sq_one j, Int.cast_one]
      have hct : conjTrans (matUInv (ε := ε) a.1) = E * a.1 * E := by
        simp only [matUInv, conjTrans_mul, conjTrans_conjTrans, conjTrans_etaSign, ← mul_assoc]; rfl
      rw [hct]
      change (E * a.1 * E) * E * (E * conjTrans a.1 * E) = E
      have h1 : (E * a.1 * E) * E * (E * conjTrans a.1 * E) =
          E * (a.1 * (E * (E * (E * (conjTrans a.1 * E))))) := by simp only [mul_assoc]
      have h2 : E * (E * (E * (conjTrans a.1 * E))) = E * (conjTrans a.1 * E) := by
        rw [← mul_assoc E E, hs, one_mul]
      have h3 : E * (a.1 * (E * (conjTrans a.1 * E))) =
          E * ((a.1 * E * conjTrans a.1) * E) := by simp only [mul_assoc]
      rw [h1, h2, h3, a.2.2, hs, mul_one],
    by
      set E : Matrix (Fin n) (Fin n) (RI R) := etaSign (fun j => (ε j : R))
      have hs : E * E = 1 := etaSign_sq _ fun j => by
        rw [← Int.cast_mul, hεs.sq_one j, Int.cast_one]
      have hct : conjTrans (matUInv (ε := ε) a.1) = E * a.1 * E := by
        simp only [matUInv, conjTrans_mul, conjTrans_conjTrans, conjTrans_etaSign, ← mul_assoc]; rfl
      rw [hct]
      change (E * conjTrans a.1 * E) * E * (E * a.1 * E) = E
      have h1 : (E * conjTrans a.1 * E) * E * (E * a.1 * E) =
          E * (conjTrans a.1 * (E * (E * (E * (a.1 * E))))) := by simp only [mul_assoc]
      have h2 : E * (E * (E * (a.1 * E))) = E * (a.1 * E) := by
        rw [← mul_assoc E E, hs, one_mul]
      have h3 : E * (conjTrans a.1 * (E * (a.1 * E))) =
          E * ((conjTrans a.1 * E * a.1) * E) := by simp only [mul_assoc]
      rw [h1, h2, h3, a.2.1, hs, mul_one]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel a := Subtype.ext (matU_inv_mul hεs.sq_one a)

@[simp] lemma MatU2.one_val {R : Type*} [CommRing R] : (1 : MatU2 R).1 = 1 := rfl
@[simp] lemma MatU2.mul_val {R : Type*} [CommRing R] (a b : MatU2 R) : (a * b).1 = a.1 * b.1 := rfl
@[simp] lemma MatU3.one_val {R : Type*} [CommRing R] : (1 : MatU3 R).1 = 1 := rfl
@[simp] lemma MatU3.mul_val {R : Type*} [CommRing R] (a b : MatU3 R) : (a * b).1 = a.1 * b.1 := rfl

lemma mem_MatU2_iff {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) (RI R)) :
    (conjTrans M * etaSign (fun j => (eps2 j : R)) * M = etaSign (fun j => (eps2 j : R)) ∧
     M * etaSign (fun j => (eps2 j : R)) * conjTrans M = etaSign (fun j => (eps2 j : R))) ↔
    conjTrans M * M = 1 ∧ M * conjTrans M = 1 := by
  have heta : etaSign (fun j : Fin 2 => (eps2 j : R)) = -1 := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [etaSign, eps2] <;> exact RI.ext (by simp) (by simp)
  rw [heta]
  simp [neg_eq_iff_eq_neg]

instance instTopMatU {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    TopologicalSpace (MatU n ε R) := TopologicalSpace.induced Subtype.val inferInstance

lemma isInducing_matU_val {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    Topology.IsInducing (Subtype.val : MatU n ε R → Matrix (Fin n) (Fin n) (RI R)) := ⟨rfl⟩

lemma continuous_matU_val {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (Subtype.val : MatU n ε R → Matrix (Fin n) (Fin n) (RI R)) :=
  continuous_induced_dom

instance {n : ℕ} {ε : Fin n → ℤ} {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    T2Space (MatU n ε R) :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_matU_val

lemma continuous_matU_mk {X : Type*} [TopologicalSpace X] {n : ℕ} {ε : Fin n → ℤ}
    {R : Type*} [CommRing R] [TopologicalSpace R] {f : X → MatU n ε R}
    (hf : Continuous (fun x => (f x).1)) : Continuous f :=
  continuous_induced_rng.mpr hf

lemma continuous_matU_inv {n : ℕ} {ε : Fin n → ℤ} {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fun g : MatU n ε R => matUInv (ε := ε) g.1) := by
  have hc : Continuous (fun _ : MatU n ε R => etaSign (fun j => (ε j : R))) := continuous_const
  have hct : Continuous (fun g : MatU n ε R => conjTrans g.1) :=
    continuous_pi fun j => continuous_pi fun k =>
      continuous_conjRI.comp ((continuous_apply j).comp
        ((continuous_apply k).comp continuous_matU_val))
  exact (hc.matrix_mul hct).matrix_mul hc

instance {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup (MatU n ε R) where
  continuous_mul := continuous_matU_mk
    ((continuous_matU_val.comp continuous_fst).matrix_mul
      (continuous_matU_val.comp continuous_snd))
  continuous_inv := continuous_matU_mk continuous_matU_inv

def MatU.mapHom {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R S : Type*} [CommRing R] [CommRing S]
    (_hε : ∀ j, ε j * ε j = 1) (φ : R →+* S) :
MatU n ε R →* MatU n ε S := by
  have heta : (etaSign (fun j => (ε j : R))).map (RI.mapRingHom φ) =
      etaSign (fun j => (ε j : S)) := by
    ext j k
    by_cases h : j = k
    · subst h; simp [etaSign]; exact RI.ext (map_intCast φ (ε j)) (map_zero φ)
    · simp [etaSign, Matrix.diagonal_apply_ne _ h]
  have hct : ∀ M : Matrix (Fin n) (Fin n) (RI R),
      conjTrans (M.map (RI.mapRingHom φ)) = (conjTrans M).map (RI.mapRingHom φ) := by
    intro M; ext j k; exact (RI.mapRingHom_conj φ (M k j)).symm
  refine
    { toFun := fun g => ⟨g.1.map (RI.mapRingHom φ), ?_, ?_⟩
      map_one' := Subtype.ext (map_one (RingHom.mapMatrix (RI.mapRingHom φ)))
      map_mul' := fun a b => Subtype.ext (map_mul (RingHom.mapMatrix (RI.mapRingHom φ)) a.1 b.1) }
  · have h := congrArg (RingHom.mapMatrix (RI.mapRingHom φ)) g.2.1
    simp only [map_mul, RingHom.mapMatrix_apply, ← hct, heta] at h; exact h
  · have h := congrArg (RingHom.mapMatrix (RI.mapRingHom φ)) g.2.2
    simp only [map_mul, RingHom.mapMatrix_apply, ← hct, heta] at h; exact h

@[simp] lemma MatU.mapHom_val {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R S : Type*}
    [CommRing R] [CommRing S] (hε : ∀ j, ε j * ε j = 1) (φ : R →+* S) (g : MatU n ε R) :
    (MatU.mapHom hε φ g).1 = g.1.map (RI.mapRingHom φ) := rfl

lemma MatU.continuous_mapHom {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R S : Type*}
    [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    (hε : ∀ j, ε j * ε j = 1) {φ : R →+* S} (hφ : Continuous φ) :
    Continuous (MatU.mapHom hε φ) := by
  exact continuous_matU_mk (continuous_pi fun j => continuous_pi fun k =>
    (RI.continuous_mapRingHom hφ).comp
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_matU_val)))

def blockDiag1Raw {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) (RI R)) :
    Matrix (Fin 3) (Fin 3) (RI R) :=
  !![1, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1]

lemma blockDiag1Raw_mem {R : Type*} [CommRing R] (g : MatU2 R) :
    conjTrans (blockDiag1Raw g.1) * etaSign (fun j => (eps3 j : R)) * blockDiag1Raw g.1 =
      etaSign (fun j => (eps3 j : R)) ∧
    blockDiag1Raw g.1 * etaSign (fun j => (eps3 j : R)) * conjTrans (blockDiag1Raw g.1) =
      etaSign (fun j => (eps3 j : R)) := by
  have h12 := (mem_MatU2_iff g.1).mp g.2
  have entry2 : ∀ (X : Matrix (Fin 2) (Fin 2) (RI R)), X = 1 →
      X 0 0 = 1 ∧ X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 1 := fun X hX => by
    rw [hX]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h00, h01, h10, h11⟩ := entry2 _ h12.1
  obtain ⟨k00, k01, k10, k11⟩ := entry2 _ h12.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTrans_apply] at h00 h01 h10 h11 k00 k01 k10 k11
  have heta : etaSign (fun j => (eps3 j : R)) = !![(1 : RI R), 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [etaSign, eps3] <;> exact RI.ext (by simp) (by simp)
  rw [heta]
  constructor <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [blockDiag1Raw, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination -h00
  · linear_combination -h01
  · linear_combination -h10
  · linear_combination -h11
  · linear_combination -k00
  · linear_combination -k01
  · linear_combination -k10
  · linear_combination -k11

def blockDiag1 {R : Type*} [CommRing R] : MatU2 R →* MatU3 R where
  toFun g := ⟨blockDiag1Raw g.1, blockDiag1Raw_mem g⟩
  map_one' := Subtype.ext (by ext j k; fin_cases j <;> fin_cases k <;> rfl)
  map_mul' a b := Subtype.ext (by
    change blockDiag1Raw (a.1 * b.1) = blockDiag1Raw a.1 * blockDiag1Raw b.1
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [blockDiag1Raw, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three])

@[simp] lemma blockDiag1_val {R : Type*} [CommRing R] (g : MatU2 R) :
    (blockDiag1 g).1 = blockDiag1Raw g.1 := rfl

/-! #### Equivalence and homeomorphism between `UnitaryPoints` and `MatU` -/

section TensorBridge

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [Module QI W] [IsScalarTower ℚ QI W]

noncomputable def tensorVecEquiv {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI))
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (R ⊗[ℚ] W) ≃ₗ[R] (Fin n → RI R) where
  toFun := LinearMap.liftBaseChange R
    { toFun := fun w j => qiToRI R (e w j)
      map_add' := fun u v => funext fun j => by simp [map_add]
      map_smul' := fun q w => funext fun j => RI.ext
        (by
          have : (e (q • w) j).re = q * (e w j).re := by
            rw [← algebraMap_smul QI q w, map_smul]; simp
          simp [this])
        (by
          have : (e (q • w) j).im = q * (e w j).im := by
            rw [← algebraMap_smul QI q w, map_smul]; simp
          simp [this]) }
  invFun f := ∑ j : Fin n,
    ((f j).re ⊗ₜ[ℚ] e.symm (Pi.single j ⟨1, 0⟩) +
     (f j).im ⊗ₜ[ℚ] e.symm (Pi.single j ⟨0, 1⟩))
  left_inv x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, RI.smul_re, RI.smul_im, qiToRI_re, qiToRI_im]
      have hterm : ∀ (q : ℚ) (u : W), (r * algebraMap ℚ R q) ⊗ₜ[ℚ] u = r ⊗ₜ[ℚ] (q • u) := by
        intro q u
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      have hsum : ∑ j : Fin n,
          ((r * algebraMap ℚ R (e w j).re) ⊗ₜ[ℚ] e.symm (Pi.single j ⟨1, 0⟩) +
           (r * algebraMap ℚ R (e w j).im) ⊗ₜ[ℚ] e.symm (Pi.single j ⟨0, 1⟩)) =
          r ⊗ₜ[ℚ] ∑ j : Fin n,
            ((e w j).re • e.symm (Pi.single j ⟨1, 0⟩) +
             (e w j).im • e.symm (Pi.single j ⟨0, 1⟩)) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (r * algebraMap ℚ R (e w j).re) ⊗ₜ[ℚ] _ +
          (r * algebraMap ℚ R (e w j).im) ⊗ₜ[ℚ] _ = _
        rw [hterm, hterm, TensorProduct.tmul_add]
      rw [hsum]
      congr 1
      apply e.injective
      ext k
      simp only [map_sum, map_add, Finset.sum_apply, Pi.add_apply]
      have hq : ∀ (q : ℚ) (v : Fin n → QI), (e (q • e.symm v)) k = q • v k := by
        intro q v
        rw [← algebraMap_smul QI q, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
          algebraMap_smul]
      simp_rw [hq]
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same]; exact QI.ext (by simp) (by simp)
      · intro j _ hjk; rw [Pi.single_eq_of_ne (Ne.symm hjk), Pi.single_eq_of_ne (Ne.symm hjk)]; simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add, Pi.add_apply, RI.add_re, RI.add_im, TensorProduct.add_tmul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      abel
  right_inv f := by
    ext k
    simp only [map_sum, map_add, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same]; exact RI.ext (by simp) (by simp)
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  map_add' := map_add _
  map_smul' := map_smul _

@[simp] lemma tensorVecEquiv_tmul {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI))
    (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) (w : W) (j : Fin n) :
    tensorVecEquiv e R (r ⊗ₜ[ℚ] w) j = r • qiToRI R (e w j) := by
  simp [tensorVecEquiv]

lemma tensorVecEquiv_scalarAction {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI))
    (R : Type*) [CommRing R] [Algebra ℚ R] (a : QI) (x : R ⊗[ℚ] W) (j : Fin n) :
    tensorVecEquiv e R (scalarAction (F := ℚ) R a x) j =
      qiToRI R a * tensorVecEquiv e R x j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w =>
    simp only [scalarAction, LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply,
      tensorVecEquiv_tmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    apply RI.ext <;> simp only [RI.smul_re, RI.smul_im, RI.mul_re, RI.mul_im] <;> ring
  | add x y hx hy => simp [map_add, hx, hy, mul_add]

lemma tensorVecEquiv_baseForm {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI)) (ε : Fin n → ℤ)
    (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (hH : ∀ u v : W, H u v = ∑ j : Fin n, (ε j : QI) * e u j * conjQI (e v j))
    (R : Type*) [CommRing R] [Algebra ℚ R] (x y : R ⊗[ℚ] W) :
    tensorQIEquiv R ((toFBilin (F := ℚ) H).baseChange R x y) =
      ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * tensorVecEquiv e R x j *
        conjRI (tensorVecEquiv e R y j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      rw [LinearMap.BilinMap.baseChange_tmul, tensorQIEquiv_tmul]
      change (r * s) • qiToRI R (H u v) = _
      rw [hH u v, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, tensorVecEquiv_tmul]
      apply RI.ext <;> simp <;> ring
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, hy₁, hy₂, map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, map_add, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, hx₁, hx₂, map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

lemma tensorVecEquiv_map {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI))
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : R ⊗[ℚ] W) (j : Fin n) :
    tensorVecEquiv e S (TensorProduct.map φ.toLinearMap (LinearMap.id : W →ₗ[ℚ] W) x) j =
      RI.mapRingHom φ.toRingHom (tensorVecEquiv e R x j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      tensorVecEquiv_tmul]
    exact RI.ext (by simp [φ.commutes]) (by simp [φ.commutes])
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

noncomputable def unitaryMatMulEquiv {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI)) (ε : Fin n → ℤ) [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (hH : ∀ u v : W, H u v = ∑ j : Fin n, (ε j : QI) * e u j * conjQI (e v j))
    (R : Type*) [CommRing R] [Algebra ℚ R] :
UnitaryPoints (F := ℚ) H R ≃* MatU n ε R := by
  let Φ := tensorVecEquiv e R
  let stdB : Fin n → (Fin n → RI R) := fun k => Pi.single k 1
  have hri : ∀ (f : (Fin n → RI R) →ₗ[R] (Fin n → RI R)),
      (∀ (a : QI) (v : Fin n → RI R), f (fun j => qiToRI R a * v j) =
        fun j => qiToRI R a * f v j) →
      ∀ (v : Fin n → RI R) (j : Fin n), f v j = ∑ k : Fin n, f (stdB k) j * v k := by
    intro f hcomm v j
    have hv : v = ∑ k : Fin n,
        ((v k).re • stdB k + (v k).im • (fun m => qiToRI R ⟨0, 1⟩ * stdB k m)) := by
      ext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, stdB]
      rw [Finset.sum_eq_single m]
      · simp only [Pi.single_eq_same]
        exact RI.ext (by simp [qiToRI]) (by simp [qiToRI])
      · intro k _ hkm
        simp only [Pi.single_eq_of_ne' hkm]
        exact RI.ext (by simp) (by simp)
      · intro hm; exact absurd (Finset.mem_univ m) hm
    conv_lhs => rw [hv]
    simp only [map_sum, map_add, map_smul, hcomm ⟨0, 1⟩, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    apply RI.ext <;> simp [qiToRI] <;> ring
  have hconj : ∀ (g : UnitaryPoints (F := ℚ) H R) (a : QI) (v : Fin n → RI R),
      (Φ.toLinearMap.comp (g.1.val.comp Φ.symm.toLinearMap)) (fun j => qiToRI R a * v j) =
      fun j => qiToRI R a * (Φ.toLinearMap.comp (g.1.val.comp Φ.symm.toLinearMap)) v j := by
    intro g a v
    have hsc : Φ.symm (fun j => qiToRI R a * v j) = scalarAction (F := ℚ) R a (Φ.symm v) := by
      apply Φ.injective; ext j
      rw [Φ.apply_symm_apply, tensorVecEquiv_scalarAction, Φ.apply_symm_apply]
    ext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsc]
    have hca : g.1.val (scalarAction (F := ℚ) R a (Φ.symm v)) = scalarAction (F := ℚ) R a (g.1.val (Φ.symm v)) := LinearMap.congr_fun (g.2.1 a) (Φ.symm v)
    rw [hca, tensorVecEquiv_scalarAction]
  have hform : ∀ (M : Matrix (Fin n) (Fin n) (RI R)),
      (∀ u v : Fin n → RI R,
        ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * M.mulVec u j * conjRI (M.mulVec v j) =
        ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * u j * conjRI (v j)) ↔
      conjTrans M * etaSign (fun j => (ε j : R)) * M = etaSign (fun j => (ε j : R)) := by
    intro M
    constructor
    · intro h; ext k l
      have hkl := h (stdB l) (stdB k)
      have hmul : ∀ m j, M.mulVec (stdB m) j = M j m := fun m j => by
        simp [Matrix.mulVec, dotProduct, stdB, Pi.single_apply]
      simp_rw [hmul] at hkl
      calc (conjTrans M * etaSign (fun j => (ε j : R)) * M) k l
          = ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * M j l * conjRI (M j k) := by
            simp only [Matrix.mul_apply, conjTrans_apply, etaSign, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * stdB l j * conjRI (stdB k j) := hkl
        _ = etaSign (fun j => (ε j : R)) k l := by
            by_cases h' : k = l
            · subst h'
              rw [Finset.sum_eq_single k]
              · simp [stdB, etaSign]
              · intro j _ hjk; simp [stdB, Pi.single_eq_of_ne hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            · rw [etaSign, Matrix.diagonal_apply_ne _ h', Finset.sum_eq_zero]
              intro j _
              by_cases hjl : j = l
              · subst hjl; simp [stdB, Pi.single_eq_of_ne (Ne.symm h')]
              · simp [stdB, Pi.single_eq_of_ne hjl]
    · intro h u v
      have hentry : ∀ k l,
          ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * M j l * conjRI (M j k) =
          etaSign (fun j => (ε j : R)) k l := by
        intro k l
        rw [← h]
        simp only [Matrix.mul_apply, conjTrans_apply, etaSign, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc ∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * M.mulVec u j * conjRI (M.mulVec v j)
          = ∑ k : Fin n, ∑ l : Fin n,
              (∑ j : Fin n, (⟨(ε j : R), 0⟩ : RI R) * M j l * conjRI (M j k)) *
              u l * conjRI (v k) := by
            simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : Fin n, (⟨(ε k : R), 0⟩ : RI R) * u k * conjRI (v k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · rw [hentry k k, etaSign, Matrix.diagonal_apply_eq]
            · intro l _ hlk
              rw [hentry k l, etaSign, Matrix.diagonal_apply_ne _ (Ne.symm hlk), zero_mul, zero_mul]
            · intro hk; exact absurd (Finset.mem_univ k) hk
  let fwd : UnitaryPoints (F := ℚ) H R → MatU n ε R := fun g =>
    let f := Φ.toLinearMap.comp (g.1.val.comp Φ.symm.toLinearMap)
    let finv := Φ.toLinearMap.comp (g.1.inv.comp Φ.symm.toLinearMap)
    let M : Matrix (Fin n) (Fin n) (RI R) := Matrix.of fun j k => f (stdB k) j
    let N : Matrix (Fin n) (Fin n) (RI R) := Matrix.of fun j k => finv (stdB k) j
    have hfM : ∀ v, f v = M.mulVec v := fun v => funext fun j => by
      rw [hri f (hconj g) v j]; simp [M, Matrix.mulVec, dotProduct]
    have hMN : M * N = 1 := by
      ext j k
      have : f (finv (stdB k)) j = stdB k j := by
        simp only [f, finv, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
        have hvi : g.1.val (g.1.inv (Φ.symm (stdB k))) = Φ.symm (stdB k) := LinearMap.congr_fun g.1.val_inv _
        rw [hvi, LinearEquiv.apply_symm_apply]
      rw [hfM] at this
      simp only [M, N, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        stdB, Matrix.one_apply, Pi.single_apply] at this ⊢
      simpa [eq_comm] using this
    have hM : conjTrans M * etaSign (fun j => (ε j : R)) * M = etaSign (fun j => (ε j : R)) := by
      refine (hform M).mp fun u v => ?_
      rw [← hfM u, ← hfM v]
      have hpres := congrArg (tensorQIEquiv R) (g.2.2 (Φ.symm u) (Φ.symm v))
      rw [tensorVecEquiv_baseForm e ε H hH R, tensorVecEquiv_baseForm e ε H hH R] at hpres
      simpa [f, Φ] using hpres
    ⟨M, hM, matU_of_left_right hε hMN hM⟩
  let mkLin : Matrix (Fin n) (Fin n) (RI R) → ((R ⊗[ℚ] W) →ₗ[R] (R ⊗[ℚ] W)) := fun M =>
    Φ.symm.toLinearMap.comp
      (LinearMap.comp
        ({ toFun := fun v => M.mulVec v
           map_add' := fun u v => Matrix.mulVec_add M u v
           map_smul' := fun r v => funext fun j => by
             simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.mul_smul_comm,
               RingHom.id_apply, Finset.smul_sum] } : (Fin n → RI R) →ₗ[R] (Fin n → RI R))
        Φ.toLinearMap)
  have hmk_mul : ∀ A B, mkLin A * mkLin B = mkLin (A * B) := fun A B => LinearMap.ext fun x => by
    simp [mkLin, Module.End.mul_apply, Matrix.mulVec_mulVec]
  have hmk_one : mkLin 1 = 1 := LinearMap.ext fun x => by simp [mkLin]
  let bwd : MatU n ε R → UnitaryPoints (F := ℚ) H R := fun m =>
    ⟨⟨mkLin m.1, mkLin (matUInv (ε := ε) m.1),
      by rw [hmk_mul, matU_mul_inv hε m, hmk_one],
      by rw [hmk_mul, matU_inv_mul hε m, hmk_one]⟩,
     by
       intro a; apply LinearMap.ext; intro x
       apply Φ.injective; ext j
       change Φ (Φ.symm (m.1.mulVec (Φ (scalarAction (F := ℚ) R a x)))) j =
         Φ (scalarAction (F := ℚ) R a (Φ.symm (m.1.mulVec (Φ x)))) j
       rw [Φ.apply_symm_apply, tensorVecEquiv_scalarAction, Φ.apply_symm_apply]
       simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
       refine Finset.sum_congr rfl fun k _ => by
         change m.1 j k * tensorVecEquiv e R (scalarAction (F := ℚ) R a x) k = _
         rw [tensorVecEquiv_scalarAction]; ring,
     by
       intro x y
       apply (tensorQIEquiv R).injective
       rw [tensorVecEquiv_baseForm e ε H hH R, tensorVecEquiv_baseForm e ε H hH R]
       have hx : tensorVecEquiv e R ((mkLin m.1) x) = m.1.mulVec (Φ x) := Φ.apply_symm_apply _
       have hy : tensorVecEquiv e R ((mkLin m.1) y) = m.1.mulVec (Φ y) := Φ.apply_symm_apply _
       rw [hx, hy]
       exact (hform m.1).mpr m.2.1 (Φ x) (Φ y)⟩
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun g => by
        apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro x
        apply Φ.injective; ext j
        have := hri (Φ.toLinearMap.comp (g.1.val.comp Φ.symm.toLinearMap)) (hconj g) (Φ x) j
        change Φ (Φ.symm ((Matrix.of fun a b => Φ (g.1.val (Φ.symm (stdB b))) a).mulVec (Φ x))) j =
          Φ (g.1.val x) j
        rw [Φ.apply_symm_apply]
        have h' : Φ (g.1.val (Φ.symm (Φ x))) j =
            ∑ k : Fin n, Φ (g.1.val (Φ.symm (stdB k))) j * Φ x k := this
        rw [Φ.symm_apply_apply] at h'
        simpa [Matrix.mulVec, dotProduct] using h'.symm
      right_inv := fun m => Subtype.ext (by
        ext j k
        change Φ (Φ.symm (m.1.mulVec (Φ (Φ.symm (stdB k))))) j = m.1 j k
        rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        simp [Matrix.mulVec, dotProduct, stdB, Pi.single_apply])
      map_mul' := fun g₁ g₂ => Subtype.ext (by
        ext j k
        have h1 := hri (Φ.toLinearMap.comp (g₁.1.val.comp Φ.symm.toLinearMap)) (hconj g₁)
          ((Φ.toLinearMap.comp (g₂.1.val.comp Φ.symm.toLinearMap)) (stdB k)) j
        change Φ (g₁.1.val (g₂.1.val (Φ.symm (stdB k)))) j =
          ∑ l : Fin n, Φ (g₁.1.val (Φ.symm (stdB l))) j * Φ (g₂.1.val (Φ.symm (stdB k))) l
        have h1' : Φ (g₁.1.val (Φ.symm (Φ (g₂.1.val (Φ.symm (stdB k)))))) j =
            ∑ l : Fin n, Φ (g₁.1.val (Φ.symm (stdB l))) j * Φ (g₂.1.val (Φ.symm (stdB k))) l := h1
        rwa [Φ.symm_apply_apply] at h1') }

lemma unitaryMatMulEquiv_apply_vec {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI)) (ε : Fin n → ℤ) [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (hH : ∀ u v : W, H u v = ∑ j : Fin n, (ε j : QI) * e u j * conjQI (e v j))
    (R : Type*) [CommRing R] [Algebra ℚ R]
    (g : UnitaryPoints (F := ℚ) H R) (x : R ⊗[ℚ] W) :
    tensorVecEquiv e R (g.1.val x) =
      (unitaryMatMulEquiv e ε hε H hH R g).1.mulVec (tensorVecEquiv e R x) := by
  let Φ := tensorVecEquiv e R
  have hg := (unitaryMatMulEquiv e ε hε H hH R).symm_apply_apply g
  have hri : ∀ v : Fin n → RI R,
      Φ (g.1.val (Φ.symm v)) = (unitaryMatMulEquiv e ε hε H hH R g).1.mulVec v := by
    intro v; ext j
    have hv : v = ∑ k : Fin n,
        ((v k).re • (Pi.single k 1 : Fin n → RI R) +
         (v k).im • (fun m => qiToRI R ⟨0, 1⟩ * (Pi.single k 1 : Fin n → RI R) m)) := by
      ext m; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single m]
      · simp only [Pi.single_eq_same]; exact RI.ext (by simp) (by simp)
      · intro k _ hkm; apply RI.ext <;> simp [Pi.single_eq_of_ne (Ne.symm hkm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hsc : ∀ (a : QI) (u : Fin n → RI R),
        Φ (g.1.val (Φ.symm (fun m => qiToRI R a * u m))) =
        fun m => qiToRI R a * Φ (g.1.val (Φ.symm u)) m := fun a u => by
      have hu : Φ.symm (fun m => qiToRI R a * u m) = scalarAction (F := ℚ) R a (Φ.symm u) :=
        Φ.injective (funext fun m => by rw [Φ.apply_symm_apply, tensorVecEquiv_scalarAction, Φ.apply_symm_apply])
      ext m; rw [hu, show g.1.val (scalarAction (F := ℚ) R a (Φ.symm u)) =
        scalarAction (F := ℚ) R a (g.1.val (Φ.symm u)) from LinearMap.congr_fun (g.2.1 a) _,
        tensorVecEquiv_scalarAction]
    have hlin : ∀ u₁ u₂, Φ (g.1.val (Φ.symm (u₁ + u₂))) =
        Φ (g.1.val (Φ.symm u₁)) + Φ (g.1.val (Φ.symm u₂)) := fun u₁ u₂ => by simp [map_add]
    have hsm : ∀ (r : R) u, Φ (g.1.val (Φ.symm (r • u))) = r • Φ (g.1.val (Φ.symm u)) :=
      fun r u => by simp [map_smul]
    let ψ : (Fin n → RI R) →ₗ[R] (Fin n → RI R) :=
      { toFun := fun u => Φ (g.1.val (Φ.symm u)), map_add' := hlin, map_smul' := hsm }
    change ψ v j = (unitaryMatMulEquiv e ε hε H hH R g).1.mulVec v j
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    have hi : ψ (fun m => qiToRI R ⟨0, 1⟩ * (Pi.single k 1 : Fin n → RI R) m) =
        fun m => qiToRI R ⟨0, 1⟩ * ψ (Pi.single k 1) m := hsc ⟨0, 1⟩ _
    rw [hi]; dsimp only
    change (v k).re • ψ (Pi.single k 1) j + (v k).im • (qiToRI R ⟨0, 1⟩ * ψ (Pi.single k 1) j) =
      ψ (Pi.single k 1) j * v k
    apply RI.ext <;> simp <;> ring
  simpa [Φ] using hri (Φ x)

lemma unitaryMatMulEquiv_homeo {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI)) (ε : Fin n → ℤ) [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (hH : ∀ u v : W, H u v = ∑ j : Fin n, (ε j : QI) * e u j * conjQI (e v j))
    (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R] :
    @IsHomeomorph _ _ (unitaryTopology (F := ℚ) H R) instTopMatU
      (unitaryMatMulEquiv e ε hε H hH R) := by
  let τU : TopologicalSpace (UnitaryPoints (F := ℚ) H R) := unitaryTopology (F := ℚ) H R
  let τT : TopologicalSpace (R ⊗[ℚ] W) := moduleTopology R (R ⊗[ℚ] W)
  have hMT : @IsModuleTopology R _ (R ⊗[ℚ] W) _ _ τT := ⟨rfl⟩
  let Φ := tensorVecEquiv e R
  have hΦ_cont : @Continuous (R ⊗[ℚ] W) (Fin n → RI R) τT _ Φ := by
    let _ : TopologicalSpace (R ⊗[ℚ] W) := τT
    have _ : IsModuleTopology R (R ⊗[ℚ] W) := hMT
    have _ : ContinuousAdd (R ⊗[ℚ] W) := ModuleTopology.continuousAdd R (R ⊗[ℚ] W)
    have _ : ContinuousSMul R (R ⊗[ℚ] W) := ModuleTopology.continuousSMul R (R ⊗[ℚ] W)
    exact IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
  have hΦs_cont : @Continuous (Fin n → RI R) (R ⊗[ℚ] W) _ τT Φ.symm := by
    let _ : TopologicalSpace (R ⊗[ℚ] W) := τT
    have _ : IsModuleTopology R (R ⊗[ℚ] W) := hMT
    have _ : ContinuousAdd (R ⊗[ℚ] W) := ModuleTopology.continuousAdd R (R ⊗[ℚ] W)
    have _ : ContinuousSMul R (R ⊗[ℚ] W) := ModuleTopology.continuousSMul R (R ⊗[ℚ] W)
    exact IsModuleTopology.continuous_of_linearMap Φ.symm.toLinearMap
  let E := unitaryMatMulEquiv e ε hε H hH R
  have hfwd : @Continuous _ _ τU _ E := by
    let _ : TopologicalSpace (UnitaryPoints (F := ℚ) H R) := τU
    refine continuous_matU_mk (continuous_pi fun j => continuous_pi fun k => ?_)
    let wk : W := e.symm (Pi.single k 1)
    let _ : TopologicalSpace (UnitaryPoints (F := ℚ) H R) := τU
    let _ : TopologicalSpace (R ⊗[ℚ] W) := τT
    have hdom : Continuous (fun g : UnitaryPoints (F := ℚ) H R =>
        (fun v : W => g.1.val (1 ⊗ₜ[ℚ] v), fun v : W => g.1.inv (1 ⊗ₜ[ℚ] v))) :=
      continuous_induced_dom
    have h1 : Continuous (fun g : UnitaryPoints (F := ℚ) H R => g.1.val (1 ⊗ₜ[ℚ] wk)) :=
      (continuous_apply wk).comp (continuous_fst.comp hdom)
    have h2 : Continuous (fun g : UnitaryPoints (F := ℚ) H R => Φ (g.1.val (1 ⊗ₜ[ℚ] wk)) j) :=
      (continuous_apply j).comp (hΦ_cont.comp h1)
    convert h2 using 1
    ext g
    rw [show Φ (g.1.val (1 ⊗ₜ[ℚ] wk)) = (E g).1.mulVec (Φ (1 ⊗ₜ[ℚ] wk)) from
      unitaryMatMulEquiv_apply_vec e ε hε H hH R g (1 ⊗ₜ[ℚ] wk)]
    have hwk : Φ (1 ⊗ₜ[ℚ] wk) = Pi.single k 1 := by
      ext m; simp only [Φ, wk, tensorVecEquiv_tmul, LinearEquiv.apply_symm_apply,
        Pi.single_apply, one_smul]
      split_ifs <;> exact RI.ext (by simp) (by simp)
    rw [hwk]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hmulVec_cont : ∀ w : W,
      Continuous (fun M : Matrix (Fin n) (Fin n) (RI R) =>
        M.mulVec (Φ (1 ⊗ₜ[ℚ] w))) := fun w =>
    continuous_pi fun j => by
      change Continuous (fun M : Matrix (Fin n) (Fin n) (RI R) =>
        ∑ k : Fin n, M j k * Φ (1 ⊗ₜ[ℚ] w) k)
      exact continuous_finsetSum Finset.univ fun k _ =>
        Continuous.mul ((continuous_apply k).comp (continuous_apply j)) continuous_const
  have hinv_cont : Continuous (fun m : MatU n ε R => matUInv (ε := ε) m.1) := continuous_matU_inv
  have hbwd : @Continuous _ _ _ τU E.symm := by
    let _ : TopologicalSpace (R ⊗[ℚ] W) := τT
    rw [continuous_induced_rng]
    refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
    · refine (hΦs_cont.comp ((hmulVec_cont w).comp continuous_matU_val)).congr fun m => ?_
      apply Φ.injective
      change Φ (Φ.symm (m.1.mulVec (Φ (1 ⊗ₜ[ℚ] w)))) = Φ ((E.symm m).1.val (1 ⊗ₜ[ℚ] w))
      rw [Φ.apply_symm_apply,
        unitaryMatMulEquiv_apply_vec e ε hε H hH R (E.symm m) (1 ⊗ₜ[ℚ] w)]
      exact congrArg (fun x : MatU n ε R => x.1.mulVec (Φ (1 ⊗ₜ[ℚ] w))) (E.apply_symm_apply m).symm
    · refine (hΦs_cont.comp ((hmulVec_cont w).comp hinv_cont)).congr fun m => ?_
      apply Φ.injective
      change Φ (Φ.symm ((matUInv (ε := ε) m.1).mulVec (Φ (1 ⊗ₜ[ℚ] w)))) =
        Φ ((E.symm m)⁻¹.1.val (1 ⊗ₜ[ℚ] w))
      rw [Φ.apply_symm_apply, ← map_inv E.symm,
        unitaryMatMulEquiv_apply_vec e ε hε H hH R (E.symm m⁻¹) (1 ⊗ₜ[ℚ] w),
        E.apply_symm_apply]; rfl
  exact ⟨hfwd, (Homeomorph.isOpenMap
    { toEquiv := E.toEquiv, continuous_toFun := hfwd, continuous_invFun := hbwd }), E.bijective⟩

lemma projectsAlong_iff_mat {n : ℕ} (e : W ≃ₗ[QI] (Fin n → QI)) (ε : Fin n → ℤ) [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (H : W →ₗ[QI] W →ₛₗ[conjQI.toRingHom] QI)
    (hH : ∀ u v : W, H u v = ∑ j : Fin n, (ε j : QI) * e u j * conjQI (e v j))
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (g : UnitaryPoints (F := ℚ) H R) (gS : UnitaryPoints (F := ℚ) H S) :
    ProjectsAlong (F := ℚ) H φ g gS ↔
      unitaryMatMulEquiv e ε hε H hH S gS =
        MatU.mapHom hε φ.toRingHom (unitaryMatMulEquiv e ε hε H hH R g) := by
  let ER := unitaryMatMulEquiv e ε hε H hH R
  let ES := unitaryMatMulEquiv e ε hε H hH S
  constructor
  · intro h; apply Subtype.ext; ext j k
    have hk := congr_fun (congrArg (tensorVecEquiv e S) (h (e.symm (Pi.single k 1)))) j
    rw [tensorVecEquiv_map] at hk
    have hkR := unitaryMatMulEquiv_apply_vec e ε hε H hH R g (1 ⊗ₜ[ℚ] e.symm (Pi.single k 1))
    have hkS := unitaryMatMulEquiv_apply_vec e ε hε H hH S gS (1 ⊗ₜ[ℚ] e.symm (Pi.single k 1))
    rw [hkR, hkS] at hk
    have h1R : tensorVecEquiv e R (1 ⊗ₜ[ℚ] e.symm (Pi.single k 1)) = Pi.single k 1 := by
      ext m; simp only [tensorVecEquiv_tmul, LinearEquiv.apply_symm_apply, Pi.single_apply, one_smul]
      split_ifs <;> exact RI.ext (by simp) (by simp)
    have h1S : tensorVecEquiv e S (1 ⊗ₜ[ℚ] e.symm (Pi.single k 1)) = Pi.single k 1 := by
      ext m; simp only [tensorVecEquiv_tmul, LinearEquiv.apply_symm_apply, Pi.single_apply, one_smul]
      split_ifs <;> exact RI.ext (by simp) (by simp)
    rw [h1R, h1S] at hk
    simpa [ER, ES, MatU.mapHom_val, Matrix.mulVec, dotProduct, Pi.single_apply] using hk.symm
  · intro h w
    apply (tensorVecEquiv e S).injective; ext j
    rw [tensorVecEquiv_map, unitaryMatMulEquiv_apply_vec e ε hε H hH S gS,
      unitaryMatMulEquiv_apply_vec e ε hε H hH R g, h]
    simp only [MatU.mapHom_val, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [tensorVecEquiv_tmul, one_smul, RI.mapRingHom_qiToRI φ]

end TensorBridge

lemma formB_sum (u v : V3) :
    formB u v = ∑ j : Fin 3, (eps3 j : QI) * u j * conjQI (v j) := by
  rw [formB_apply]; simp [Fin.sum_univ_three, eps3]; ring

lemma formB'_sum (u v : Vprime) :
    formB' u v = ∑ j : Fin 2, (eps2 j : QI) * vprimeEquiv u j * conjQI (vprimeEquiv v j) := by
  have hu : u.1 0 = 0 := (mem_Vprime_iff u.1).mp u.2
  have hv : v.1 0 = 0 := (mem_Vprime_iff v.1).mp v.2
  change formB u.1 v.1 = _
  rw [formB_apply]; simp [Fin.sum_univ_two, eps2, vprimeEquiv, hu, hv]; ring

noncomputable def u3Equiv (R : Type*) [CommRing R] [Algebra ℚ R] :
    UnitaryPoints (F := ℚ) formB R ≃* MatU3 R :=
  unitaryMatMulEquiv (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R

noncomputable def u2Equiv (R : Type*) [CommRing R] [Algebra ℚ R] :
    UnitaryPoints (F := ℚ) formB' R ≃* MatU2 R :=
  unitaryMatMulEquiv vprimeEquiv eps2 eps2_sq formB' formB'_sum R

noncomputable def u3Homeo (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    @Homeomorph (UnitaryPoints (F := ℚ) formB R) (MatU3 R)
      (unitaryTopology (F := ℚ) formB R) instTopMatU :=
  let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB R) :=
    unitaryTopology (F := ℚ) formB R
  (unitaryMatMulEquiv_homeo (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R).homeomorph

noncomputable def u2Homeo (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    @Homeomorph (UnitaryPoints (F := ℚ) formB' R) (MatU2 R)
      (unitaryTopology (F := ℚ) formB' R) instTopMatU :=
  let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB' R) :=
    unitaryTopology (F := ℚ) formB' R
  (unitaryMatMulEquiv_homeo vprimeEquiv eps2 eps2_sq formB' formB'_sum R).homeomorph

lemma isOrthImage_of_blockDiag1 (R : Type*) [CommRing R] [Algebra ℚ R] (m : MatU2 R) :
    IsOrthImage (F := ℚ) formB vecE R ((u2Equiv R).symm m) ((u3Equiv R).symm (blockDiag1 m)) := by
  have hsub : ∀ x : R ⊗[ℚ] Vprime,
      tensorVecEquiv (LinearEquiv.refl QI V3) R
        (((Vprime.restrictScalars ℚ).subtype.baseChange R) x) =
      ![0, tensorVecEquiv vprimeEquiv R x 0, tensorVecEquiv vprimeEquiv R x 1] := by
    let pad : (Fin 2 → RI R) →ₗ[R] (Fin 3 → RI R) :=
      { toFun := fun u => ![0, u 0, u 1]
        map_add' := fun u v => by ext j; fin_cases j <;> simp
        map_smul' := fun r u => by ext j; fin_cases j <;> simp }
    let fL : R ⊗[ℚ] (Vprime.restrictScalars ℚ) →ₗ[R] (Fin 3 → RI R) :=
      (tensorVecEquiv (LinearEquiv.refl QI V3) R).toLinearMap.comp
        ((Vprime.restrictScalars ℚ).subtype.baseChange R)
    let fR : R ⊗[ℚ] (Vprime.restrictScalars ℚ) →ₗ[R] (Fin 3 → RI R) :=
      pad.comp (tensorVecEquiv vprimeEquiv R).toLinearMap
    have hLR : ∀ z : R ⊗[ℚ] (Vprime.restrictScalars ℚ), fL z = fR z := fun z =>
      TensorProduct.induction_on z
        (by rw [fL.map_zero, fR.map_zero])
        (fun r w => by
          have hw0 : w.1 0 = 0 := (mem_Vprime_iff w.1).mp w.2
          ext j; fin_cases j
          · change r • qiToRI R (w.1 0) = 0; rw [hw0]; exact RI.ext (by simp) (by simp)
          · rfl
          · rfl)
        (fun y₁ y₂ h₁ h₂ => by rw [fL.map_add, fR.map_add, h₁, h₂])
    exact fun x => hLR x
  constructor
  · apply (tensorVecEquiv (LinearEquiv.refl QI V3) R).injective
    dsimp only [u3Equiv]; rw [unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R, MulEquiv.apply_symm_apply]
    ext j; fin_cases j <;> simp [blockDiag1_val, blockDiag1Raw, vecE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro w
    apply (tensorVecEquiv (LinearEquiv.refl QI V3) R).injective
    rw [hsub]; dsimp only [u3Equiv, u2Equiv]
    rw [unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R, MulEquiv.apply_symm_apply,
      unitaryMatMulEquiv_apply_vec vprimeEquiv eps2 eps2_sq formB' formB'_sum R, MulEquiv.apply_symm_apply]
    have hw0 : w.1 0 = 0 := (mem_Vprime_iff w.1).mp w.2
    ext j; fin_cases j <;>
      simp [blockDiag1_val, blockDiag1Raw, vprimeEquiv, hw0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]

/-! ### Section 3. Compact matrix subgroups over `Q_p` and `R`, and local factors `K'_v` -/

instance factPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance factPrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

lemma padic_norm_int_eq_one {p : ℕ} [Fact p.Prime] (z : ℤ) (h : ¬ ((p : ℤ) ∣ z)) :
    ‖(z : ℚ_[p])‖ = 1 := by
  change ‖((z : ℤ_[p]) : ℚ_[p])‖ = 1
  change ‖(z : ℤ_[p])‖ = 1
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun hlt => h ((PadicInt.norm_int_lt_one_iff_dvd z).mp hlt))

lemma padic_norm_int_le_one {p : ℕ} [Fact p.Prime] (z : ℤ) : ‖(z : ℚ_[p])‖ ≤ 1 :=
  PadicInt.norm_le_one (z : ℤ_[p])

lemma padic_trace_norm_le_one_of_isIntegral {p n : ℕ} [Fact p.Prime]
    {X : Matrix (Fin n) (Fin n) ℚ_[p]} (hintX : IsIntegral ℤ_[p] X) :
    ‖Matrix.trace X‖ ≤ 1 := by
  obtain ⟨P, hPmon, hPX⟩ := hintX
  let L := AlgebraicClosure ℚ_[p]
  let ι : ℚ_[p] →+* L := algebraMap ℚ_[p] L
  let XL : Matrix (Fin n) (Fin n) L := X.map ι
  have hXL_eval : Polynomial.aeval XL (P.map (algebraMap ℤ_[p] L)) = 0 := by
    have hmap : RingHom.mapMatrix ι (Polynomial.aeval X P) = 0 := by rw [Polynomial.aeval_def, hPX, map_zero]
    rw [Polynomial.aeval_map_algebraMap]
    have : Polynomial.aeval XL P = RingHom.mapMatrix ι (Polynomial.aeval X P) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hsm : ∀ (z : ℤ_[p]) (M : Matrix (Fin n) (Fin n) ℚ_[p]),
          RingHom.mapMatrix ι (algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) z * M) =
            algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) L) z * RingHom.mapMatrix ι M := by
        intro z M; rw [map_mul]; congr 1
        ext j k
        by_cases h : j = k
        · subst h
          change ι ((algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) z) j j) =
            (algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) L) z) j j
          have hQ : (algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) z) j j = (z : ℚ_[p]) := by
            rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
              Algebra.smul_def, mul_one]; rfl
          have hL : (algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) L) z) j j = algebraMap ℤ_[p] L z := by
            rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
              Algebra.smul_def, mul_one]
          rw [hQ, hL]; rfl
        · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          simp [Matrix.one_apply_ne h]
      rw [hsm, map_pow]; rfl
    rw [this, hmap]
  have hroot_int : ∀ α ∈ XL.charpoly.roots, IsIntegral ℤ_[p] α := by
    intro α hα
    have hα0 : XL.charpoly.eval α = 0 := Polynomial.isRoot_of_mem_roots hα
    have hdet0 : (XL - α • (1 : Matrix (Fin n) (Fin n) L)).det = 0 := by
      have : (α • (1 : Matrix (Fin n) (Fin n) L) - XL).det = 0 := by
        have hsc : α • (1 : Matrix (Fin n) (Fin n) L) = Matrix.scalar (Fin n) α := by
          ext j k; by_cases h : j = k
          · subst h; simp
          · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
        rw [hsc, ← Matrix.eval_charpoly XL α, hα0]
      have hnot : ¬ IsUnit (XL - α • (1 : Matrix (Fin n) (Fin n) L)) := by
        intro hu
        have hu' : IsUnit (α • (1 : Matrix (Fin n) (Fin n) L) - XL) := by
          rw [show α • (1 : Matrix (Fin n) (Fin n) L) - XL = -(XL - α • 1) by abel]
          exact hu.neg
        exact not_isUnit_zero (this ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu')
      by_contra hne
      exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    refine ⟨P, hPmon, ?_⟩
    change Polynomial.eval₂ (algebraMap ℤ_[p] L) α P = 0
    rw [← Polynomial.eval_map (f := algebraMap ℤ_[p] L)]
    set PL : L[X] := P.map (algebraMap ℤ_[p] L)
    by_contra hne
    have hdiv : PL = (PL /ₘ (Polynomial.X - C α)) * (Polynomial.X - C α) + C (PL.eval α) := by
      have h1 := (Polynomial.modByMonic_add_div PL (Polynomial.X - C α)).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
      linear_combination h1
    have hev := congrArg (Polynomial.aeval XL) hdiv
    rw [hXL_eval] at hev
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hev
    have hunit : (-(PL.eval α)⁻¹ • (Polynomial.aeval XL (PL /ₘ (Polynomial.X - C α)))) *
        (XL - α • 1) = 1 := by
      have hmul : (Polynomial.aeval XL (PL /ₘ (Polynomial.X - C α))) * (XL - α • 1) =
          -(PL.eval α) • 1 := by
        exact eq_neg_of_add_eq_zero_left hev.symm |> fun h => by simpa [neg_smul] using h
      rw [smul_mul_assoc, hmul, smul_smul, neg_mul_neg, inv_mul_cancel₀ hne, one_smul]
    have hdet1 := congrArg Matrix.det hunit
    simp only [Matrix.det_mul, Matrix.det_one] at hdet1
    change _ * (XL - α • (1 : Matrix (Fin n) (Fin n) L)).det = 1 at hdet1
    have hdet0' : (XL - α • (1 : Matrix (Fin n) (Fin n) L)).det = 0 := hdet0
    rw [hdet0', mul_zero] at hdet1
    exact zero_ne_one hdet1
  have htrL : ι X.trace = XL.charpoly.roots.sum := by
    have : ι X.trace = XL.trace := by simp [XL, Matrix.trace, map_sum]
    rw [this]
    exact Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits XL.charpoly)
  have hint_trL : IsIntegral ℤ_[p] (ι X.trace) := by
    rw [htrL]
    exact IsIntegral.multiset_sum hroot_int
  have hint_tr : IsIntegral ℤ_[p] X.trace :=
    let _ : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq' rfl
    (isIntegral_algebraMap_iff ι.injective).mp hint_trL
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p]) (x := X.trace)).mp hint_tr
  rw [← hz]
  exact z.2

lemma padic_trace_norm_le_one {p n : ℕ} [Fact p.Prime]
    (S : Set (Matrix (Fin n) (Fin n) ℚ_[p]))
    (h1 : (1 : Matrix (Fin n) (Fin n) ℚ_[p]) ∈ S)
    (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (hcomp : IsCompact S) {X : Matrix (Fin n) (Fin n) ℚ_[p]} (hX : X ∈ S) :
    ‖Matrix.trace X‖ ≤ 1 := by
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ A ∈ S, ∀ j k : Fin n, ‖A j k‖ ≤ C := by
    have hbdd : ∀ j k : Fin n, ∃ c : ℝ, ∀ A ∈ S, ‖A j k‖ ≤ c := fun j k => by
      have hc : IsCompact ((fun A : Matrix (Fin n) (Fin n) ℚ_[p] => A j k) '' S) :=
        hcomp.image ((continuous_apply k).comp (continuous_apply j))
      obtain ⟨c, hc'⟩ := hc.isBounded.subset_closedBall 0
      exact ⟨c, fun A hA => by simpa [mem_closedBall_zero_iff] using hc' ⟨A, hA, rfl⟩⟩
    choose c hc using hbdd
    exact ⟨∑ j : Fin n, ∑ k : Fin n, max (c j k) 0, fun A hA j k =>
      (hc j k A hA).trans ((le_max_left _ _).trans
        ((Finset.single_le_sum (fun l _ => le_max_right (c j l) 0) (Finset.mem_univ k)).trans
          (Finset.single_le_sum
            (fun i _ => Finset.sum_nonneg fun l _ => le_max_right (c i l) 0)
            (Finset.mem_univ j))))⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C ≤ (p : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hp_gt1
    exact ⟨m, le_of_lt hm⟩
  have hS_scale : ∀ A ∈ S, ∀ j k : Fin n, ‖(p : ℚ_[p]) ^ m * A j k‖ ≤ 1 := by
    intro A hA j k
    rw [norm_mul, norm_pow, hp_norm, inv_pow]
    calc ((p : ℝ) ^ m)⁻¹ * ‖A j k‖ ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left ((hC A hA j k).trans hm) (inv_nonneg.mpr (pow_nonneg hp_pos.le m))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero m hp_pos.ne')
  let Msub : Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) := Submodule.span ℤ_[p] S
  have hA_scale : ∀ A ∈ Msub, ∀ j k : Fin n, ‖(p : ℚ_[p]) ^ m * A j k‖ ≤ 1 := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx => exact hS_scale x hx
    | zero => intro j k; simp
    | add x y _ _ hx hy =>
      intro j k
      simpa [mul_add] using (Padic.nonarchimedean _ _).trans (max_le (hx j k) (hy j k))
    | smul z x _ hx =>
      intro j k
      change ‖(p : ℚ_[p]) ^ m * ((z : ℚ_[p]) * x j k)‖ ≤ 1
      rw [mul_left_comm, norm_mul]
      exact mul_le_one₀ z.2 (norm_nonneg _) (hx j k)
  let scaleMap : Msub →ₗ[ℤ_[p]] (Fin n → Fin n → ℤ_[p]) :=
    { toFun := fun A j k => ⟨(p : ℚ_[p]) ^ m * A.1 j k, hA_scale A.1 A.2 j k⟩
      map_add' := fun A B => by ext j k; change (p : ℚ_[p]) ^ m * (A.1 j k + B.1 j k) = (p : ℚ_[p]) ^ m * A.1 j k + (p : ℚ_[p]) ^ m * B.1 j k; ring
      map_smul' := fun z A => by
        ext j k
        change (p : ℚ_[p]) ^ m * ((z : ℚ_[p]) * A.1 j k) = (z : ℚ_[p]) * ((p : ℚ_[p]) ^ m * A.1 j k)
        ring }
  have hscale_inj : Function.Injective scaleMap := by
    intro A B hAB
    have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    apply Subtype.ext; ext j k
    have := congrArg Subtype.val (congr_fun (congr_fun hAB j) k)
    exact mul_left_cancel₀ hp0 this
  have hnoeth : IsNoetherian ℤ_[p] Msub :=
    isNoetherian_of_injective scaleMap hscale_inj
  let Aalg : Subalgebra ℤ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    { carrier := Msub
      mul_mem' := fun {a b} ha hb =>
        Submodule.span_induction
          (fun x hx => Submodule.span_induction
            (fun y hy => Submodule.subset_span (hmul x hx y hy))
            (by simp) (fun y₁ y₂ _ _ h₁ h₂ => by rw [mul_add]; exact Msub.add_mem h₁ h₂)
            (fun z y _ hy => by rw [mul_smul_comm]; exact Msub.smul_mem z hy) hb)
          (by simp) (fun x₁ x₂ _ _ h₁ h₂ => by rw [add_mul]; exact Msub.add_mem h₁ h₂)
          (fun z x _ hx => by rw [smul_mul_assoc]; exact Msub.smul_mem z hx) ha
      one_mem' := Submodule.subset_span h1
      add_mem' := Msub.add_mem
      zero_mem' := Msub.zero_mem
      algebraMap_mem' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Msub.smul_mem z (Submodule.subset_span h1) }
  have hintX : IsIntegral ℤ_[p] X :=
    isIntegral_of_submodule_noetherian Aalg hnoeth X (Submodule.subset_span hX)
  exact padic_trace_norm_le_one_of_isIntegral hintX

/-- Realification `M_2(RI Q_p) →+* M_4(Q_p)` with trace `2 * (M 0 0 + M 1 1).re`. -/
def mat2ToMat4 {R : Type*} [CommRing R] :
    Matrix (Fin 2) (Fin 2) (RI R) →* Matrix (Fin 4) (Fin 4) R where
  toFun M :=
    !![(M 0 0).re, -(M 0 0).im, (M 0 1).re, -(M 0 1).im;
       (M 0 0).im,  (M 0 0).re, (M 0 1).im,  (M 0 1).re;
       (M 1 0).re, -(M 1 0).im, (M 1 1).re, -(M 1 1).im;
       (M 1 0).im,  (M 1 0).re, (M 1 1).im,  (M 1 1).re]
  map_one' := by ext j k; fin_cases j <;> fin_cases k <;> simp
  map_mul' A B := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

lemma continuous_mat2ToMat4 {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (mat2ToMat4 (R := R)) := by
  refine continuous_pi fun j => continuous_pi fun k => ?_
  have hre : ∀ a b, Continuous (fun M : Matrix (Fin 2) (Fin 2) (RI R) => (M a b).re) :=
    fun a b => RI.continuous_re.comp ((continuous_apply b).comp (continuous_apply a))
  have him : ∀ a b, Continuous (fun M : Matrix (Fin 2) (Fin 2) (RI R) => (M a b).im) :=
    fun a b => RI.continuous_im.comp ((continuous_apply b).comp (continuous_apply a))
  fin_cases j <;> fin_cases k <;> dsimp only [mat2ToMat4, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail]
  all_goals first | exact hre _ _ | exact him _ _ | exact (him _ _).neg

lemma trace_mat2ToMat4 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) (RI R)) :
    Matrix.trace (mat2ToMat4 M) = 2 * ((M 0 0).re + (M 1 1).re) := by
  simp [Matrix.trace, Fin.sum_univ_four, mat2ToMat4]; ring

def u2Int (p : ℕ) [Fact p.Prime] : Subgroup (MatU2 ℚ_[p]) where
  carrier := {g | ∀ j k : Fin 2, ‖(g.1 j k).re‖ ≤ 1 ∧ ‖(g.1 j k).im‖ ≤ 1}
  one_mem' j k := by fin_cases j <;> fin_cases k <;> simp
  mul_mem' {a b} ha hb j k := by
    simp only [MatU2.mul_val, Matrix.mul_apply, Fin.sum_univ_two, RI.add_re, RI.add_im,
      RI.mul_re, RI.mul_im]
    have hbd : ∀ x y z w : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
        ‖x * y - z * w‖ ≤ 1 ∧ ‖x * y + z * w‖ ≤ 1 := fun x y z w hx hy hz hw => by
      have h1 : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      have h2 : ‖z * w‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw
      exact ⟨by rw [sub_eq_add_neg]; exact (Padic.nonarchimedean _ _).trans (max_le h1 (by rwa [norm_neg])),
             (Padic.nonarchimedean _ _).trans (max_le h1 h2)⟩
    constructor
    · exact (Padic.nonarchimedean _ _).trans
        (max_le (hbd _ _ _ _ (ha j 0).1 (hb 0 k).1 (ha j 0).2 (hb 0 k).2).1
                (hbd _ _ _ _ (ha j 1).1 (hb 1 k).1 (ha j 1).2 (hb 1 k).2).1)
    · exact (Padic.nonarchimedean _ _).trans
        (max_le (hbd _ _ _ _ (ha j 0).1 (hb 0 k).2 (ha j 0).2 (hb 0 k).1).2
                (hbd _ _ _ _ (ha j 1).1 (hb 1 k).2 (ha j 1).2 (hb 1 k).1).2)
  inv_mem' {a} ha j k := by
    have hval : (a⁻¹ : MatU2 ℚ_[p]).1 = conjTrans a.1 := by
      change matUInv (ε := eps2) a.1 = conjTrans a.1
      have heta : etaSign (fun l : Fin 2 => (eps2 l : ℚ_[p])) = -1 := by
        ext l m; fin_cases l <;> fin_cases m <;> simp [etaSign, eps2] <;> exact RI.ext (by simp) (by simp)
      simp [matUInv, heta]
    rw [hval, conjTrans_apply]
    exact ⟨(ha k j).1, by simpa using (ha k j).2⟩

lemma isCompact_matU2_ball (p : ℕ) [Fact p.Prime] (R0 : ℝ) :
    IsCompact {g : MatU2 ℚ_[p] | ∀ j k : Fin 2, ‖(g.1 j k).re‖ ≤ R0 ∧ ‖(g.1 j k).im‖ ≤ R0} := by
  let box : Set (Matrix (Fin 2) (Fin 2) (RI ℚ_[p])) :=
    Set.univ.pi fun j => Set.univ.pi fun k =>
      (fun z : RI ℚ_[p] => (z.re, z.im)) ⁻¹'
        (Metric.closedBall (0 : ℚ_[p]) R0 ×ˢ Metric.closedBall (0 : ℚ_[p]) R0)
  have hcb : IsCompact (Metric.closedBall (0 : ℚ_[p]) R0) := isCompact_closedBall 0 R0
  have hri_homeo : RI ℚ_[p] ≃ₜ ℚ_[p] × ℚ_[p] :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun z => RI.ext rfl rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩ }
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => by
      have : (fun z : RI ℚ_[p] => (z.re, z.im)) ⁻¹'
          (Metric.closedBall (0 : ℚ_[p]) R0 ×ˢ Metric.closedBall (0 : ℚ_[p]) R0) =
          (fun q : ℚ_[p] × ℚ_[p] => (⟨q.1, q.2⟩ : RI ℚ_[p])) ''
            (Metric.closedBall (0 : ℚ_[p]) R0 ×ˢ Metric.closedBall (0 : ℚ_[p]) R0) := by
        ext z; exact ⟨fun hz => ⟨(z.re, z.im), hz, RI.ext rfl rfl⟩,
          fun ⟨⟨_, _⟩, h, rfl⟩ => h⟩
      rw [this]; exact (hcb.prod hcb).image (RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩)
  have hclosed_U : IsClosed {M : Matrix (Fin 2) (Fin 2) (RI ℚ_[p]) |
      conjTrans M * etaSign (fun j => (eps2 j : ℚ_[p])) * M = etaSign (fun j => (eps2 j : ℚ_[p])) ∧
      M * etaSign (fun j => (eps2 j : ℚ_[p])) * conjTrans M = etaSign (fun j => (eps2 j : ℚ_[p]))} := by
    have hct : Continuous (conjTrans : Matrix (Fin 2) (Fin 2) (RI ℚ_[p]) → _) :=
      continuous_pi fun j => continuous_pi fun k =>
        continuous_conjRI.comp ((continuous_apply j).comp (continuous_apply k))
    exact (isClosed_eq ((hct.matrix_mul continuous_const).matrix_mul continuous_id)
      continuous_const).inter
      (isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul hct) continuous_const)
  exact isInducing_matU_val.isCompact_iff.mpr
    (by
      have hsub : Subtype.val '' {g : MatU2 ℚ_[p] |
          ∀ j k : Fin 2, ‖(g.1 j k).re‖ ≤ R0 ∧ ‖(g.1 j k).im‖ ≤ R0} =
          box ∩ {M | conjTrans M * etaSign (fun j => (eps2 j : ℚ_[p])) * M =
              etaSign (fun j => (eps2 j : ℚ_[p])) ∧
            M * etaSign (fun j => (eps2 j : ℚ_[p])) * conjTrans M =
              etaSign (fun j => (eps2 j : ℚ_[p]))} := by
        ext M; constructor
        · rintro ⟨g, hg, rfl⟩
          exact ⟨fun j _ k _ => by simpa [mem_closedBall_zero_iff] using hg j k, g.2⟩
        · rintro ⟨hM, hU⟩
          exact ⟨⟨M, hU⟩, fun j k => by simpa [mem_closedBall_zero_iff] using hM j trivial k trivial,
            rfl⟩
      exact hsub.symm ▸ hbox.inter_right hclosed_U)

lemma isCompact_u2Int (p : ℕ) [Fact p.Prime] : IsCompact (u2Int p : Set (MatU2 ℚ_[p])) :=
  isCompact_matU2_ball p 1

lemma compact_over_u2Int_bound {p : ℕ} [Fact p.Prime] {L : Subgroup (MatU2 ℚ_[p])}
    (hL : IsCompact (L : Set (MatU2 ℚ_[p]))) (hle : u2Int p ≤ L)
    {g : MatU2 ℚ_[p]} (hg : g ∈ L) (j k : Fin 2) :
    ‖(4 : ℚ_[p]) * (g.1 j k).re‖ ≤ 1 ∧ ‖(4 : ℚ_[p]) * (g.1 j k).im‖ ≤ 1 := by
  have htr : ∀ x ∈ L, ‖(2 : ℚ_[p]) * ((x.1 0 0).re + (x.1 1 1).re)‖ ≤ 1 := by
    intro x hx
    let S : Set (Matrix (Fin 4) (Fin 4) ℚ_[p]) :=
      (fun y : MatU2 ℚ_[p] => mat2ToMat4 y.1) '' (L : Set (MatU2 ℚ_[p]))
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℚ_[p]) ∈ S := ⟨1, L.one_mem, map_one mat2ToMat4⟩
    have hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, L.mul_mem ha hb, map_mul mat2ToMat4 a.1 b.1⟩
    have hS : IsCompact S := hL.image (continuous_mat2ToMat4.comp continuous_matU_val)
    have := padic_trace_norm_le_one S h1 hmul hS ⟨x, hx, rfl⟩
    rwa [trace_mat2ToMat4] at this
  have mkDiag : ∀ u v : RI ℚ_[p], conjRI u * u = 1 → conjRI v * v = 1 →
      ∃ d : MatU2 ℚ_[p], d.1 = !![u, 0; 0, v] ∧
        (‖u.re‖ ≤ 1 → ‖u.im‖ ≤ 1 → ‖v.re‖ ≤ 1 → ‖v.im‖ ≤ 1 → d ∈ u2Int p) := by
    intro u v hu hv
    refine ⟨⟨!![u, 0; 0, v], (mem_MatU2_iff _).mpr ⟨?_, ?_⟩⟩, rfl, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hv]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm _ (conjRI _), hu, hv]
    · intro h1 h2 h3 h4 a b; fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]
  have hdiag : ∀ y ∈ L,
      (‖(4 : ℚ_[p]) * (y.1 0 0).re‖ ≤ 1 ∧ ‖(4 : ℚ_[p]) * (y.1 0 0).im‖ ≤ 1) ∧
      (‖(4 : ℚ_[p]) * (y.1 1 1).re‖ ≤ 1 ∧ ‖(4 : ℚ_[p]) * (y.1 1 1).im‖ ≤ 1) := by
    intro y hy
    obtain ⟨d2, hd2, hd2m⟩ := mkDiag 1 (-1) (by simp) (by simp)
    have hd2L : d2 ∈ L := hle (hd2m (by simp) (by simp) (by simp) (by simp))
    have hplus := htr y hy
    have hminus : ‖(2 : ℚ_[p]) * ((y.1 0 0).re - (y.1 1 1).re)‖ ≤ 1 := by
      have := htr (d2 * y) (L.mul_mem hd2L hy)
      have h00 : ((d2 * y).1 0 0).re = (y.1 0 0).re := by simp [Matrix.mul_apply, hd2]
      have h11 : ((d2 * y).1 1 1).re = -(y.1 1 1).re := by simp [Matrix.mul_apply, hd2]
      rwa [h00, h11, ← sub_eq_add_neg] at this
    have hre0 : ‖(4 : ℚ_[p]) * (y.1 0 0).re‖ ≤ 1 := by
      rw [show (4 : ℚ_[p]) * (y.1 0 0).re =
        (2 : ℚ_[p]) * ((y.1 0 0).re + (y.1 1 1).re) +
        (2 : ℚ_[p]) * ((y.1 0 0).re - (y.1 1 1).re) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hplus hminus)
    have hre1 : ‖(4 : ℚ_[p]) * (y.1 1 1).re‖ ≤ 1 := by
      rw [show (4 : ℚ_[p]) * (y.1 1 1).re =
        (2 : ℚ_[p]) * ((y.1 0 0).re + (y.1 1 1).re) +
        -((2 : ℚ_[p]) * ((y.1 0 0).re - (y.1 1 1).re)) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hplus (by simpa using hminus))
    let ni : RI ℚ_[p] := ⟨0, -1⟩
    have hni : conjRI ni * ni = 1 := RI.ext (by simp [ni]) (by simp [ni])
    obtain ⟨d3, hd3, hd3m⟩ := mkDiag ni ni hni hni
    have hd3L : d3 ∈ L := hle (hd3m (by simp [ni]) (by simp [ni]) (by simp [ni]) (by simp [ni]))
    obtain ⟨d4, hd4, hd4m⟩ := mkDiag ni (-ni) hni (by simp [hni])
    have hd4L : d4 ∈ L := hle (hd4m (by simp [ni]) (by simp [ni]) (by simp [ni]) (by simp [ni]))
    have hip : ‖(2 : ℚ_[p]) * ((y.1 0 0).im + (y.1 1 1).im)‖ ≤ 1 := by
      have := htr (d3 * y) (L.mul_mem hd3L hy)
      have h00 : ((d3 * y).1 0 0).re = (y.1 0 0).im := by simp [Matrix.mul_apply, hd3, ni]
      have h11 : ((d3 * y).1 1 1).re = (y.1 1 1).im := by simp [Matrix.mul_apply, hd3, ni]
      rwa [h00, h11] at this
    have him : ‖(2 : ℚ_[p]) * ((y.1 0 0).im - (y.1 1 1).im)‖ ≤ 1 := by
      have := htr (d4 * y) (L.mul_mem hd4L hy)
      have h00 : ((d4 * y).1 0 0).re = (y.1 0 0).im := by simp [Matrix.mul_apply, hd4, ni]
      have h11 : ((d4 * y).1 1 1).re = -(y.1 1 1).im := by simp [Matrix.mul_apply, hd4, ni]
      rwa [h00, h11, ← sub_eq_add_neg] at this
    have him0 : ‖(4 : ℚ_[p]) * (y.1 0 0).im‖ ≤ 1 := by
      rw [show (4 : ℚ_[p]) * (y.1 0 0).im =
        (2 : ℚ_[p]) * ((y.1 0 0).im + (y.1 1 1).im) +
        (2 : ℚ_[p]) * ((y.1 0 0).im - (y.1 1 1).im) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hip him)
    have him1 : ‖(4 : ℚ_[p]) * (y.1 1 1).im‖ ≤ 1 := by
      rw [show (4 : ℚ_[p]) * (y.1 1 1).im =
        (2 : ℚ_[p]) * ((y.1 0 0).im + (y.1 1 1).im) +
        -((2 : ℚ_[p]) * ((y.1 0 0).im - (y.1 1 1).im)) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hip (by simpa using him))
    exact ⟨⟨hre0, him0⟩, ⟨hre1, him1⟩⟩
  let sw : MatU2 ℚ_[p] := ⟨!![0, 1; 1, 0], (mem_MatU2_iff _).mpr
    ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
     by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  have hsw : sw ∈ L := hle fun a b => by fin_cases a <;> fin_cases b <;> simp [sw]
  have hswg := hdiag (sw * g) (L.mul_mem hsw hg)
  have h10 : (sw * g).1 0 0 = g.1 1 0 := by
    rw [MatU2.mul_val]; simp [sw, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (sw * g).1 1 1 = g.1 0 1 := by
    rw [MatU2.mul_val]; simp [sw, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j <;> fin_cases k
  · exact (hdiag g hg).1
  · simpa [h01] using hswg.2
  · simpa [h10] using hswg.1
  · exact (hdiag g hg).2

lemma isMaximalCompact_u2Int_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsMaximalCompact instTopMatU (u2Int p) := by
  refine ⟨isCompact_u2Int p, fun L hL hle => le_antisymm (fun g hg j k => ?_) hle⟩
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ (p ∣ 2) := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
    exact padic_norm_int_eq_one 2 (by exact_mod_cast hndvd)
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
    rw [show (4 : ℚ_[p]) = 2 * 2 by norm_num, norm_mul, h2, mul_one]
  have hb := compact_over_u2Int_bound hL hle hg j k
  rw [norm_mul, norm_mul, h4, one_mul, one_mul] at hb
  exact hb

lemma exists_maxCompact_u2_two :
    ∃ K2 : Subgroup (MatU2 ℚ_[2]), IsMaximalCompact instTopMatU K2 := by
  have h4norm : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    rw [show (4 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) by norm_num, norm_mul, Padic.norm_p]
    norm_num
  let bigBall : Set (MatU2 ℚ_[2]) :=
    {g | ∀ j k : Fin 2, ‖(g.1 j k).re‖ ≤ 4 ∧ ‖(g.1 j k).im‖ ≤ 4}
  have hbig : IsCompact bigBall := isCompact_matU2_ball 2 4
  let fam : Set (Subgroup (MatU2 ℚ_[2])) :=
    {L | u2Int 2 ≤ L ∧ IsCompact (L : Set (MatU2 ℚ_[2]))}
  have hsub_big : ∀ L ∈ fam, (L : Set (MatU2 ℚ_[2])) ⊆ bigBall := by
    intro L ⟨hle, hLc⟩ g hg j k
    have hb := compact_over_u2Int_bound hLc hle hg j k
    rw [norm_mul, norm_mul, h4norm] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hzorn : ∀ c ⊆ fam, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ fam, ∀ z ∈ c, z ≤ ub := by
    intro c hcf hc y hy
    let U : Subgroup (MatU2 ℚ_[2]) :=
      { carrier := ⋃ z ∈ c, (z : Set (MatU2 ℚ_[2]))
        one_mem' := Set.mem_iUnion₂.mpr ⟨y, hy, y.one_mem⟩
        mul_mem' := by
          intro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨za, hza, ha'⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨zb, hzb, hb'⟩
          rcases hc.total hza hzb with hab | hba
          · exact Set.mem_iUnion₂.mpr ⟨zb, hzb, zb.mul_mem (hab ha') hb'⟩
          · exact Set.mem_iUnion₂.mpr ⟨za, hza, za.mul_mem ha' (hba hb')⟩
        inv_mem' := by
          intro a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨za, hza, ha'⟩
          exact Set.mem_iUnion₂.mpr ⟨za, hza, za.inv_mem ha'⟩ }
    let ub : Subgroup (MatU2 ℚ_[2]) := U.topologicalClosure
    have hub_sub : (ub : Set (MatU2 ℚ_[2])) ⊆ bigBall :=
      closure_minimal (Set.iUnion₂_subset fun z hz => hsub_big z (hcf hz)) hbig.isClosed
    have hub_comp : IsCompact (ub : Set (MatU2 ℚ_[2])) :=
      hbig.of_isClosed_subset isClosed_closure hub_sub
    have hle_ub : ∀ z ∈ c, z ≤ ub := fun z hz x hx =>
      subset_closure (Set.mem_iUnion₂.mpr ⟨z, hz, hx⟩)
    exact ⟨ub, ⟨(hcf hy).1.trans (hle_ub y hy), hub_comp⟩, hle_ub⟩
  obtain ⟨K2, hK2_le, hK2_max⟩ := zorn_le_nonempty₀ fam hzorn (u2Int 2) ⟨le_rfl, isCompact_u2Int 2⟩
  refine ⟨K2, hK2_max.prop.2, fun L hL hle =>
    le_antisymm (hK2_max.le_of_ge ⟨hK2_max.prop.1.trans hle, hL⟩ hle) hle⟩

/-! #### Split structure at `p = 5` and twisted compact `K'_5` -/

lemma exists_sqrt_neg_one_padic5 :
    ∃ α : ℤ_[5], (α : ℚ_[5]) ^ 2 = -1 := by
  let F : ℤ_[5][X] := X ^ 2 + 1
  have haev : F.aeval (2 : ℤ_[5]) = (5 : ℤ_[5]) := by
    simp [F]; norm_num
  have hder : F.derivative.aeval (2 : ℤ_[5]) = (4 : ℤ_[5]) := by
    simp [F]; norm_num
  have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    change ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹; exact Padic.norm_p
  have h4 : ‖(4 : ℤ_[5])‖ = 1 := padic_norm_int_eq_one 4 (by omega)
  have hnorm : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [haev, hder, h5, h4]; norm_num
  obtain ⟨α, hα, -⟩ := hensels_lemma hnorm
  refine ⟨α, ?_⟩
  have h0 : (α : ℚ_[5]) ^ 2 + 1 = 0 := by
    have := congrArg (Subtype.val : ℤ_[5] → ℚ_[5]) hα
    simpa [F] using this
  linear_combination h0

noncomputable def alpha5 : ℚ_[5] :=
  (exists_sqrt_neg_one_padic5.choose : ℚ_[5])

lemma alpha5_sq :
    alpha5 ^ 2 = -1 :=
  exists_sqrt_neg_one_padic5.choose_spec

lemma alpha5_norm_le :
    ‖alpha5‖ ≤ 1 :=
  exists_sqrt_neg_one_padic5.choose.2

lemma alpha5_ne_zero :
    alpha5 ≠ 0 := by
  intro h
  have := alpha5_sq
  rw [h] at this
  norm_num at this

/-- First-factor projection `RI Q_5 →+* Q_5`, `(a, b) ↦ a + α_5 b`. -/
noncomputable def split5Fst :
    RI ℚ_[5] →+* ℚ_[5] :=
  { toFun := fun z => z.re + alpha5 * z.im
    map_one' := by simp
    map_mul' := fun z w => by
      simp only [RI.mul_re, RI.mul_im]
      linear_combination -z.im * w.im * alpha5_sq
    map_zero' := by simp
    map_add' := fun z w => by simp; ring }

/-- Second-factor projection `RI Q_5 →+* Q_5`, `(a, b) ↦ a - α_5 b = split5Fst (conjRI z)`. -/
noncomputable def split5Snd :
    RI ℚ_[5] →+* ℚ_[5] :=
  split5Fst.comp conjRI

/-- Inverse `(x, y) ↦ ((x + y)/2, (x - y)/(2 α_5))` to `(split5Fst, split5Snd)`. -/
noncomputable def split5Inv :
    ℚ_[5] → ℚ_[5] → RI ℚ_[5] :=
  fun x y => ⟨(x + y) / 2, -(alpha5 * (x - y)) / 2⟩

lemma split5Fst_inv :
    ∀ x y : ℚ_[5], split5Fst (split5Inv x y) = x := by
  intro x y
  change (x + y) / 2 + alpha5 * (-(alpha5 * (x - y)) / 2) = x
  linear_combination -((x - y) / 2) * alpha5_sq

lemma split5Snd_inv :
    ∀ x y : ℚ_[5], split5Snd (split5Inv x y) = y := by
  intro x y
  change (x + y) / 2 + alpha5 * (-(-(alpha5 * (x - y)) / 2)) = y
  linear_combination ((x - y) / 2) * alpha5_sq

lemma split5Inv_fst_snd :
    ∀ z : RI ℚ_[5], split5Inv (split5Fst z) (split5Snd z) = z := by
  intro z
  refine RI.ext ?_ ?_
  · change ((z.re + alpha5 * z.im) + (z.re + alpha5 * -z.im)) / 2 = z.re; ring
  · change -(alpha5 * ((z.re + alpha5 * z.im) - (z.re + alpha5 * -z.im))) / 2 = z.im
    linear_combination -z.im * alpha5_sq

lemma split5Inv_mul :
    ∀ x₁ y₁ x₂ y₂ : ℚ_[5],
      split5Inv (x₁ * x₂) (y₁ * y₂) = split5Inv x₁ y₁ * split5Inv x₂ y₂ := by
  intro x₁ y₁ x₂ y₂
  rw [← split5Inv_fst_snd (split5Inv x₁ y₁ * split5Inv x₂ y₂), map_mul, map_mul,
    split5Fst_inv, split5Fst_inv, split5Snd_inv, split5Snd_inv]

lemma split5Inv_conj :
    ∀ x y : ℚ_[5], conjRI (split5Inv x y) = split5Inv y x := by
  intro x y
  exact RI.ext (by change (x + y) / 2 = (y + x) / 2; ring)
    (by change -(-(alpha5 * (x - y)) / 2) = -(alpha5 * (y - x)) / 2; ring)

/-- Conjugation of `MatU2 Q_5` via `split5` by `P_2 = [[1/5, 0], [-1/5, 1]]`. -/
noncomputable def matP2 :
    Matrix (Fin 2) (Fin 2) ℚ_[5] :=
  !![(1 / 5 : ℚ_[5]), 0; -(1 / 5 : ℚ_[5]), 1]

noncomputable def matP2Inv :
    Matrix (Fin 2) (Fin 2) ℚ_[5] :=
  !![(5 : ℚ_[5]), 0; 1, 1]

lemma matP2_mul_inv :
    matP2 * matP2Inv = 1 ∧ matP2Inv * matP2 = 1 := by
  constructor <;> (ext j k; fin_cases j <;> fin_cases k <;>
    simp [matP2, matP2Inv, Matrix.mul_apply, Fin.sum_univ_two])

noncomputable def matP2U :
    MatU2 ℚ_[5] := by
  let mk : Matrix (Fin 2) (Fin 2) ℚ_[5] → Matrix (Fin 2) (Fin 2) ℚ_[5] →
      Matrix (Fin 2) (Fin 2) (RI ℚ_[5]) :=
    fun A B => Matrix.of fun j k => split5Inv (A j k) (B j k)
  have hmk_mul : ∀ A₁ B₁ A₂ B₂, mk A₁ B₁ * mk A₂ B₂ = mk (A₁ * A₂) (B₁ * B₂) := by
    intro A₁ B₁ A₂ B₂; ext j k
    rw [← split5Inv_fst_snd ((mk A₁ B₁ * mk A₂ B₂) j k)]
    simp [mk, Matrix.mul_apply, split5Fst_inv, split5Snd_inv]
  have hmk_ct : ∀ A B, conjTrans (mk A B) = mk B.transpose A.transpose := by
    intro A B; ext j k; simp [mk, split5Inv_conj]
  have hmk_one : mk 1 1 = 1 := by
    ext j k; by_cases h : j = k
    · subst h; simp [mk]; rw [← split5Inv_fst_snd 1]; simp
    · simp [mk, Matrix.one_apply_ne h]; rw [← split5Inv_fst_snd 0]; simp
  refine ⟨mk matP2 matP2Inv.transpose, (mem_MatU2_iff _).mpr ⟨?_, ?_⟩⟩
  · rw [hmk_ct, hmk_mul, Matrix.transpose_transpose, matP2_mul_inv.2,
      ← Matrix.transpose_mul, matP2_mul_inv.2, Matrix.transpose_one, hmk_one]
  · rw [hmk_ct, hmk_mul, Matrix.transpose_transpose, matP2_mul_inv.1,
      ← Matrix.transpose_mul, matP2_mul_inv.1, Matrix.transpose_one, hmk_one]

noncomputable def k5Prime :
    Subgroup (MatU2 ℚ_[5]) :=
  (u2Int 5).map (MulAut.conj matP2U).toMonoidHom

lemma isMaximalCompact_k5Prime :
    IsMaximalCompact instTopMatU k5Prime := by
  have hodd : IsMaximalCompact instTopMatU (u2Int 5) :=
    isMaximalCompact_u2Int_of_odd (by omega)
  let inn : MatU2 ℚ_[5] ≃* MatU2 ℚ_[5] := MulAut.conj matP2U
  have hinn_cont : Continuous inn := by
    change Continuous (fun g : MatU2 ℚ_[5] => matP2U * g * matP2U⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hinns_cont : Continuous inn.symm := by
    change Continuous (fun g : MatU2 ℚ_[5] => matP2U⁻¹ * g * matP2U)
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨hodd.1.image hinn_cont, fun L hL hle => ?_⟩
  have h1 : u2Int 5 ≤ L.map inn.symm.toMonoidHom := by
    intro x hx
    exact ⟨inn x, hle ⟨x, hx, rfl⟩, inn.symm_apply_apply x⟩
  have h2 := hodd.2 (L.map inn.symm.toMonoidHom) (hL.image hinns_cont) h1
  refine le_antisymm (fun y hy => ?_) hle
  have : inn.symm y ∈ u2Int 5 := h2 ▸ ⟨y, hy, rfl⟩
  exact ⟨inn.symm y, this, inn.apply_symm_apply y⟩

lemma mem_k5Prime_unip :
    ∃ g5 ∈ k5Prime,
      g5.1.map split5Fst = matP2 * !![(1 : ℚ_[5]), 1; 0, 1] * matP2Inv := by
  let U : Matrix (Fin 2) (Fin 2) ℚ_[5] := !![1, 1; 0, 1]
  let V : Matrix (Fin 2) (Fin 2) ℚ_[5] := !![1, 0; -1, 1]
  let M0 : Matrix (Fin 2) (Fin 2) (RI ℚ_[5]) := Matrix.of fun j k => split5Inv (U j k) (V j k)
  let u0 : MatU2 ℚ_[5] := ⟨M0, (mem_MatU2_iff M0).mpr ⟨by
    ext j k; rw [← split5Inv_fst_snd ((conjTrans M0 * M0) j k), ← split5Inv_fst_snd ((1 : Matrix (Fin 2) (Fin 2) (RI ℚ_[5])) j k)]
    congr 1 <;> (fin_cases j <;> fin_cases k <;>
      simp [M0, U, V, Matrix.mul_apply, Fin.sum_univ_two, split5Inv_conj, split5Fst_inv, split5Snd_inv]),
    by
    ext j k; rw [← split5Inv_fst_snd ((M0 * conjTrans M0) j k), ← split5Inv_fst_snd ((1 : Matrix (Fin 2) (Fin 2) (RI ℚ_[5])) j k)]
    congr 1 <;> (fin_cases j <;> fin_cases k <;>
      simp [M0, U, V, Matrix.mul_apply, Fin.sum_univ_two, split5Inv_conj, split5Fst_inv, split5Snd_inv])⟩⟩
  have h2norm : ‖(2 : ℚ_[5])‖ = 1 := padic_norm_int_eq_one 2 (by omega)
  have hinv_int : ∀ x y : ℚ_[5], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖(split5Inv x y).re‖ ≤ 1 ∧ ‖(split5Inv x y).im‖ ≤ 1 := by
    intro x y hx hy
    constructor
    · change ‖(x + y) / 2‖ ≤ 1
      rw [norm_div, h2norm, div_one]
      exact (Padic.nonarchimedean x y).trans (max_le hx hy)
    · change ‖-(alpha5 * (x - y)) / 2‖ ≤ 1
      rw [norm_div, norm_neg, norm_mul, h2norm, div_one]
      refine mul_le_one₀ alpha5_norm_le (norm_nonneg _) ?_
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean x (-y)).trans (max_le hx (by simpa using hy))
  have hu0 : u0 ∈ u2Int 5 := by
    intro j k
    refine hinv_int (U j k) (V j k) ?_ ?_
    · fin_cases j <;> fin_cases k <;> simp [U]
    · fin_cases j <;> fin_cases k <;> simp [V]
  refine ⟨matP2U * u0 * matP2U⁻¹, ⟨u0, hu0, rfl⟩, ?_⟩
  have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (RI ℚ_[5]),
      (A * B).map split5Fst = A.map split5Fst * B.map split5Fst := fun A B => by
    simp [← RingHom.mapMatrix_apply]
  have hP : matP2U.1.map split5Fst = matP2 := by ext j k; simp [matP2U, split5Fst_inv]
  have hPi : (matP2U⁻¹ : MatU2 ℚ_[5]).1.map split5Fst = matP2Inv := by
    have : matP2 * (matP2U⁻¹ : MatU2 ℚ_[5]).1.map split5Fst = 1 := by
      rw [← hP, ← hmap_mul]
      change (matP2U * matP2U⁻¹).1.map split5Fst = 1
      rw [mul_inv_cancel]; ext j k; fin_cases j <;> fin_cases k <;> simp
    calc (matP2U⁻¹ : MatU2 ℚ_[5]).1.map split5Fst
        = (matP2Inv * matP2) * (matP2U⁻¹ : MatU2 ℚ_[5]).1.map split5Fst := by
          rw [matP2_mul_inv.2, one_mul]
      _ = matP2Inv := by rw [mul_assoc, this, mul_one]
  have hU : u0.1.map split5Fst = U := by ext j k; simp [u0, M0, split5Fst_inv]
  change (matP2U.1 * u0.1 * (matP2U⁻¹ : MatU2 ℚ_[5]).1).map split5Fst = _
  rw [hmap_mul, hmap_mul, hP, hU, hPi]

lemma isCompact_matU2_real : CompactSpace (MatU2 ℝ) := by
  let box : Set (Matrix (Fin 2) (Fin 2) (RI ℝ)) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ =>
      {z : RI ℝ | z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1}
  have hri : IsCompact {z : RI ℝ | z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1} := by
    have he : (ℝ × ℝ) ≃ₜ RI ℝ :=
      { toFun := fun q => ⟨q.1, q.2⟩
        invFun := fun z => (z.re, z.im)
        left_inv := fun _ => rfl
        right_inv := fun z => RI.ext rfl rfl
        continuous_toFun := RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩
        continuous_invFun := continuous_induced_dom }
    have : {z : RI ℝ | z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1} =
        (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : RI ℝ)) '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z; exact ⟨fun hz => ⟨(z.re, z.im), hz, RI.ext rfl rfl⟩,
        fun ⟨⟨_, _⟩, hab, rfl⟩ => hab⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image
      (RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hri
  have hct : Continuous (conjTrans : Matrix (Fin 2) (Fin 2) (RI ℝ) → _) :=
    continuous_pi fun j => continuous_pi fun k =>
      continuous_conjRI.comp ((continuous_apply j).comp (continuous_apply k))
  have hcl : IsClosed {M : Matrix (Fin 2) (Fin 2) (RI ℝ) |
      conjTrans M * etaSign (fun j => (eps2 j : ℝ)) * M = etaSign (fun j => (eps2 j : ℝ)) ∧
      M * etaSign (fun j => (eps2 j : ℝ)) * conjTrans M = etaSign (fun j => (eps2 j : ℝ))} :=
    (isClosed_eq ((hct.matrix_mul continuous_const).matrix_mul continuous_id)
      continuous_const).inter
    (isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul hct) continuous_const)
  refine ⟨isInducing_matU_val.isCompact_iff.mpr ?_⟩
  have hcl' : IsClosed ((Subtype.val : MatU2 ℝ → _) '' Set.univ) := by
    convert hcl using 1; ext M; exact ⟨fun ⟨g, _, h⟩ => h ▸ g.2, fun h => ⟨⟨M, h⟩, trivial, rfl⟩⟩
  refine hbox.of_isClosed_subset hcl' ?_
  rintro _ ⟨⟨M, hM⟩, _, rfl⟩ j _ k _
  have h1 := ((mem_MatU2_iff M).mp hM).1
  have hkk := congrArg RI.re (congr_fun (congr_fun h1 k) k)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTrans_apply, RI.add_re, RI.mul_re,
    conjRI_re, conjRI_im, Matrix.one_apply_eq, RI.one_re] at hkk
  have hsq : (M 0 k).re ^ 2 + (M 0 k).im ^ 2 + ((M 1 k).re ^ 2 + (M 1 k).im ^ 2) = 1 := by
    linarith
  have hjk : (M j k).re ^ 2 + (M j k).im ^ 2 ≤ 1 := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · linarith [sq_nonneg (M 1 k).re, sq_nonneg (M 1 k).im]
    · have hj1 : j'.succ = (1 : Fin 2) := congrArg Fin.succ (Fin.eq_zero j')
      rw [hj1]; linarith [sq_nonneg (M 0 k).re, sq_nonneg (M 0 k).im]
  have hj1 : (M j k).re ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_right (sq_nonneg (M j k).im)) hjk
  have hj2 : (M j k).im ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_left (sq_nonneg (M j k).re)) hjk
  exact ⟨⟨by nlinarith [sq_nonneg ((M j k).re + 1)], by nlinarith [sq_nonneg ((M j k).re - 1)]⟩,
         ⟨by nlinarith [sq_nonneg ((M j k).im + 1)], by nlinarith [sq_nonneg ((M j k).im - 1)]⟩⟩

lemma rat_infPlace_isReal (v : InfinitePlace ℚ) : InfinitePlace.IsReal v := by
  rcases v.2 with ⟨φ, hφ⟩
  refine ⟨φ, ⟨RingHom.ext fun q => ?_, Subtype.ext hφ⟩⟩
  have hq : φ = Rat.castHom ℂ := Subsingleton.elim _ _
  simp [hq]

lemma isMaximalCompact_matU2_inf (v : InfinitePlace ℚ) :
    IsMaximalCompact instTopMatU (⊤ : Subgroup (MatU2 v.Completion)) := by
  have hv : InfinitePlace.IsReal v := rat_infPlace_isReal v
  let eR : v.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have heR_iso : Isometry eR :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv
  have heR_symm_cont : Continuous eR.symm := by
    have hiso : Isometry eR.symm := fun x y => by
      rw [← heR_iso.edist_eq, eR.apply_symm_apply, eR.apply_symm_apply]
    exact hiso.continuous
  have hcomp : IsCompact (⊤ : Set (MatU2 v.Completion)) := by
    have : (⊤ : Set (MatU2 v.Completion)) =
        MatU.mapHom eps2_sq eR.symm.toRingHom '' (Set.univ : Set (MatU2 ℝ)) := by
      ext g; refine ⟨fun _ => ⟨MatU.mapHom eps2_sq eR.toRingHom g, trivial, ?_⟩, fun _ => trivial⟩
      apply Subtype.ext; ext j k; apply RI.ext <;> simp [MatU.mapHom_val]
    rw [this]
    have _ : CompactSpace (MatU2 ℝ) := isCompact_matU2_real
    exact isCompact_univ.image (MatU.continuous_mapHom eps2_sq heR_symm_cont)
  exact ⟨hcomp, fun L _ hle => top_unique hle⟩

/-! ### Section 4. Adelic single-place insertions and the good maximal compact `K'` -/

abbrev AdeleQ := AdeleRing (𝓞 ℚ) ℚ

@[simp] lemma infPlaceAlgHom_apply (v : InfinitePlace ℚ) (a : AdeleQ) :
    infPlaceAlgHom v a = a.1 v := rfl
@[simp] lemma finPlaceAlgHom_apply (v : HeightOneSpectrum (𝓞 ℚ)) (a : AdeleQ) :
    finPlaceAlgHom v a = a.2 v := rfl
@[simp] lemma infPlaceAlgHom_toRingHom_apply (v : InfinitePlace ℚ) (a : AdeleQ) :
    (infPlaceAlgHom v).toRingHom a = a.1 v := rfl
@[simp] lemma finPlaceAlgHom_toRingHom_apply (v : HeightOneSpectrum (𝓞 ℚ)) (a : AdeleQ) :
    (finPlaceAlgHom v).toRingHom a = a.2 v := rfl
@[simp] lemma MatU.one_val_gen {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R : Type*} [CommRing R] :
    (1 : MatU n ε R).1 = 1 := rfl
@[simp] lemma MatU.mul_val_gen {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] {R : Type*} [CommRing R]
    (a b : MatU n ε R) : (a * b).1 = a.1 * b.1 := rfl

noncomputable def insertInfRing (v0 : InfinitePlace ℚ) (x : v0.Completion) (d : ℚ) : AdeleQ :=
  (by
    classical
    exact fun v => if h : v = v0 then h ▸ x else algebraMap ℚ v.Completion d,
   algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) d)

@[simp] lemma insertInfRing_fst_same (v0 : InfinitePlace ℚ) (x : v0.Completion) (d : ℚ) :
    (insertInfRing v0 x d).1 v0 = x := by simp [insertInfRing]

@[simp] lemma insertInfRing_fst_ne (v0 v : InfinitePlace ℚ) (hv : v ≠ v0)
    (x : v0.Completion) (d : ℚ) :
    (insertInfRing v0 x d).1 v = algebraMap ℚ v.Completion d := by simp [insertInfRing, hv]

@[simp] lemma insertInfRing_snd (v0 : InfinitePlace ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (x : v0.Completion) (d : ℚ) :
    (insertInfRing v0 x d).2 v = algebraMap ℚ (v.adicCompletion ℚ) d := rfl

lemma continuous_insertInfRing (v0 : InfinitePlace ℚ) (d : ℚ) :
    Continuous (fun x : v0.Completion => insertInfRing v0 x d) := by
  refine Continuous.prodMk (continuous_pi fun v => ?_) continuous_const
  by_cases h : v = v0
  · subst h
    exact continuous_id.congr fun x => (insertInfRing_fst_same v x d).symm
  · exact continuous_const.congr fun x => (insertInfRing_fst_ne v0 v h x d).symm

noncomputable def insertFinRing (v0 : HeightOneSpectrum (𝓞 ℚ))
    (x : v0.adicCompletion ℚ) (d : ℚ) : AdeleQ :=
  (algebraMap ℚ (InfiniteAdeleRing ℚ) d,
   ⟨by
      classical
      exact fun v => if h : v = v0 then h ▸ x else algebraMap ℚ (v.adicCompletion ℚ) d,
    by
      classical
      have hd := (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) d).2
      filter_upwards [hd, eventually_cofinite_ne v0] with v hdv hne
      change (if h : v = v0 then h ▸ x else algebraMap ℚ (v.adicCompletion ℚ) d) ∈ _
      rw [dif_neg hne]; exact hdv⟩)

@[simp] lemma insertFinRing_snd_same (v0 : HeightOneSpectrum (𝓞 ℚ))
    (x : v0.adicCompletion ℚ) (d : ℚ) :
    (insertFinRing v0 x d).2 v0 = x :=
  dif_pos rfl

@[simp] lemma insertFinRing_snd_ne (v0 v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ v0)
    (x : v0.adicCompletion ℚ) (d : ℚ) :
    (insertFinRing v0 x d).2 v = algebraMap ℚ (v.adicCompletion ℚ) d :=
  dif_neg hv

@[simp] lemma insertFinRing_fst (v0 : HeightOneSpectrum (𝓞 ℚ)) (v : InfinitePlace ℚ)
    (x : v0.adicCompletion ℚ) (d : ℚ) :
    (insertFinRing v0 x d).1 v = algebraMap ℚ v.Completion d := rfl

lemma continuous_insertFinRing (v0 : HeightOneSpectrum (𝓞 ℚ)) (d : ℚ) :
    Continuous (fun x : v0.adicCompletion ℚ => insertFinRing v0 x d) := by
  classical
  refine Continuous.prodMk continuous_const ?_
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | v ≠ v0 ∧ algebraMap ℚ (v.adicCompletion ℚ) d ∈ v.adicCompletionIntegers ℚ}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    exact (eventually_cofinite_ne v0).and
      (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) d).2
  let fS : v0.adicCompletion ℚ →
      RestrictedProduct (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
        (fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
        (Filter.principal S) :=
    fun x => ⟨fun v => if h : v = v0 then h ▸ x else algebraMap ℚ (v.adicCompletion ℚ) d,
      Filter.mem_principal.mpr fun v hv => show (if h : v = v0 then h ▸ x else algebraMap ℚ (v.adicCompletion ℚ) d) ∈ _ by rw [dif_neg hv.1]; exact hv.2⟩
  have hfS : Continuous fS := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    refine continuous_pi fun v => ?_
    by_cases h : v = v0
    · subst h
      refine continuous_id.congr fun x => ?_
      change x = (fS x).1 v; dsimp only [fS]
      split_ifs with h'
      · rfl
      · exact absurd rfl h'
    · refine (continuous_const (y := algebraMap ℚ (v.adicCompletion ℚ) d)).congr fun x => ?_
      change algebraMap ℚ (v.adicCompletion ℚ) d = (fS x).1 v; dsimp only [fS]
      split_ifs
      rfl
  exact (RestrictedProduct.continuous_inclusion hS).comp hfS

noncomputable def insertInfMat {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (_hε : ∀ j, ε j * ε j = 1)
    (v0 : InfinitePlace ℚ) :
MatU n ε v0.Completion →* MatU n ε AdeleQ := by
  classical
  let mkM : Matrix (Fin n) (Fin n) (RI v0.Completion) → Matrix (Fin n) (Fin n) (RI AdeleQ) :=
    fun M => Matrix.of fun j k =>
      ⟨insertInfRing v0 (M j k).re (if j = k then 1 else 0),
       insertInfRing v0 (M j k).im 0⟩
  have hext : ∀ a b : AdeleQ,
      (∀ v : InfinitePlace ℚ, a.1 v = b.1 v) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ), a.2 v = b.2 v) → a = b := fun a b h1 h2 =>
    Prod.ext (funext h1) (DFunLike.ext _ _ h2)
  have hri_ext : ∀ z w : RI AdeleQ,
      (∀ v : InfinitePlace ℚ,
        RI.mapRingHom (infPlaceAlgHom v).toRingHom z =
          RI.mapRingHom (infPlaceAlgHom v).toRingHom w) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        RI.mapRingHom (finPlaceAlgHom v).toRingHom z =
          RI.mapRingHom (finPlaceAlgHom v).toRingHom w) → z = w := fun z w h1 h2 =>
    RI.ext (hext _ _ (fun v => congrArg RI.re (h1 v)) (fun v => congrArg RI.re (h2 v)))
           (hext _ _ (fun v => congrArg RI.im (h1 v)) (fun v => congrArg RI.im (h2 v)))
  have hproj_inf : ∀ (M : Matrix (Fin n) (Fin n) (RI v0.Completion)) (v : InfinitePlace ℚ),
      (mkM M).map (RI.mapRingHom (infPlaceAlgHom v).toRingHom) =
        if h : v = v0 then h ▸ M else 1 := by
    intro M v; ext j k
    by_cases hv : v = v0
    · subst hv; apply RI.ext <;> simp [mkM]
    · by_cases hjk : j = k
      · subst hjk; apply RI.ext <;> (simp [mkM, hv]; try rfl)
      · apply RI.ext <;> simp [mkM, hv, hjk, Matrix.one_apply_ne hjk]
  have hproj_fin : ∀ (M : Matrix (Fin n) (Fin n) (RI v0.Completion))
      (v : HeightOneSpectrum (𝓞 ℚ)),
      (mkM M).map (RI.mapRingHom (finPlaceAlgHom v).toRingHom) = 1 := by
    intro M v; ext j k
    by_cases hjk : j = k
    · subst hjk; apply RI.ext <;> (simp [mkM]; try rfl)
    · apply RI.ext <;> simp [mkM, hjk, Matrix.one_apply_ne hjk]
  have hmk_mul : ∀ A B, mkM (A * B) = mkM A * mkM B := by
    intro A B; ext j k; apply hri_ext
    · intro v
      have := congr_fun (congr_fun (hproj_inf (A * B) v) j) k
      simp only [Matrix.map_apply] at this; rw [this]
      symm; change ((mkM A * mkM B).map (RI.mapRingHom (infPlaceAlgHom v).toRingHom)) j k = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hproj_inf, hproj_inf]
      by_cases hv : v = v0
      · subst hv; simp
      · simp [hv]
    · intro v
      have := congr_fun (congr_fun (hproj_fin (A * B) v) j) k
      simp only [Matrix.map_apply] at this; rw [this]
      symm; change ((mkM A * mkM B).map (RI.mapRingHom (finPlaceAlgHom v).toRingHom)) j k = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hproj_fin, hproj_fin, mul_one]
  have hmk_one : mkM 1 = 1 := by
    ext j k; apply hri_ext
    · intro v
      have hif : (if h : v = v0 then h ▸ (1 : Matrix (Fin n) (Fin n) (RI v0.Completion)) else 1) =
          (1 : Matrix (Fin n) (Fin n) (RI v.Completion)) := by
        by_cases hv : v = v0
        · subst hv; simp
        · exact dif_neg hv
      have h1 := congr_fun (congr_fun (hproj_inf 1 v) j) k
      simp only [Matrix.map_apply, hif] at h1; rw [h1]
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.one_apply_eq]; exact (map_one _).symm
      · simp [Matrix.one_apply_ne hjk]
    · intro v
      have h1 := congr_fun (congr_fun (hproj_fin 1 v) j) k
      simp only [Matrix.map_apply] at h1; rw [h1]
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.one_apply_eq]; exact (map_one _).symm
      · simp [Matrix.one_apply_ne hjk]
  have hmem : ∀ g : MatU n ε v0.Completion,
      conjTrans (mkM g.1) * etaSign (fun j => (ε j : AdeleQ)) * mkM g.1 =
        etaSign (fun j => (ε j : AdeleQ)) ∧
      mkM g.1 * etaSign (fun j => (ε j : AdeleQ)) * conjTrans (mkM g.1) =
        etaSign (fun j => (ε j : AdeleQ)) := by
    intro g
    have hcheck : ∀ {S : Type} [CommRing S] (φ : AdeleQ →+* S)
        (hM : (mkM g.1).map (RI.mapRingHom φ) = 1 ∨
          (conjTrans ((mkM g.1).map (RI.mapRingHom φ)) * etaSign (fun j => (ε j : S)) *
            ((mkM g.1).map (RI.mapRingHom φ)) = etaSign (fun j => (ε j : S)) ∧
           ((mkM g.1).map (RI.mapRingHom φ)) * etaSign (fun j => (ε j : S)) *
            conjTrans ((mkM g.1).map (RI.mapRingHom φ)) = etaSign (fun j => (ε j : S))))
        (j k : Fin n),
        RI.mapRingHom φ ((conjTrans (mkM g.1) * etaSign (fun l => (ε l : AdeleQ)) * mkM g.1) j k) =
          RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) ∧
        RI.mapRingHom φ ((mkM g.1 * etaSign (fun l => (ε l : AdeleQ)) * conjTrans (mkM g.1)) j k) =
          RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) := by
      intro S _ φ hM j k
      have heta : (etaSign (fun l => (ε l : AdeleQ))).map (RI.mapRingHom φ) =
          etaSign (fun l => (ε l : S)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [etaSign]; exact RI.ext (map_intCast φ _) (map_zero φ)
        · simp [etaSign, Matrix.diagonal_apply_ne _ hab]
      have hct : (conjTrans (mkM g.1)).map (RI.mapRingHom φ) =
          conjTrans ((mkM g.1).map (RI.mapRingHom φ)) := by ext a b; simp
      have hrewrite : ∀ X Y Z : Matrix (Fin n) (Fin n) (RI AdeleQ),
          RI.mapRingHom φ ((X * Y * Z) j k) =
            (X.map (RI.mapRingHom φ) * Y.map (RI.mapRingHom φ) * Z.map (RI.mapRingHom φ)) j k := by
        intro X Y Z
        change (RingHom.mapMatrix (RI.mapRingHom φ) (X * Y * Z)) j k = _
        rw [map_mul, map_mul]; rfl
      rw [hrewrite, hrewrite, hct, heta]
      have heta_jk : RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) =
          etaSign (fun l => (ε l : S)) j k := by
        rw [← heta]; rfl
      rw [heta_jk]
      rcases hM with h1 | ⟨hl, hr⟩
      · rw [h1, conjTrans_one, one_mul, mul_one]; exact ⟨rfl, rfl⟩
      · exact ⟨congr_fun (congr_fun hl j) k, congr_fun (congr_fun hr j) k⟩
    constructor <;> (ext j k; apply hri_ext)
    · intro v; refine (hcheck (infPlaceAlgHom v).toRingHom ?_ j k).1
      rw [hproj_inf]; by_cases hv : v = v0
      · subst hv; rw [dif_pos rfl]; exact Or.inr g.2
      · rw [dif_neg hv]; exact Or.inl rfl
    · intro v; refine (hcheck (finPlaceAlgHom v).toRingHom ?_ j k).1
      rw [hproj_fin]; exact Or.inl rfl
    · intro v; refine (hcheck (infPlaceAlgHom v).toRingHom ?_ j k).2
      rw [hproj_inf]; by_cases hv : v = v0
      · subst hv; rw [dif_pos rfl]; exact Or.inr g.2
      · rw [dif_neg hv]; exact Or.inl rfl
    · intro v; refine (hcheck (finPlaceAlgHom v).toRingHom ?_ j k).2
      rw [hproj_fin]; exact Or.inl rfl
  exact
    { toFun := fun g => ⟨mkM g.1, hmem g⟩
      map_one' := Subtype.ext hmk_one
      map_mul' := fun a b => Subtype.ext (hmk_mul a.1 b.1) }

lemma continuous_insertInfMat {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : InfinitePlace ℚ) :
    Continuous (insertInfMat hε v0) :=
  continuous_matU_mk (continuous_pi fun j => continuous_pi fun k =>
    RI.continuous_iff.mpr
      ⟨(continuous_insertInfRing v0 _).comp
        (RI.continuous_re.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val))),
       (continuous_insertInfRing v0 0).comp
        (RI.continuous_im.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val)))⟩)

lemma mapHom_insertInfMat_same {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : InfinitePlace ℚ) (g : MatU n ε v0.Completion) :
    MatU.mapHom hε (infPlaceAlgHom v0).toRingHom (insertInfMat hε v0 g) = g := by
  apply Subtype.ext; ext j k; apply RI.ext
  · change (insertInfRing v0 (g.1 j k).re (if j = k then 1 else 0)).1 v0 = (g.1 j k).re
    simp
  · change (insertInfRing v0 (g.1 j k).im 0).1 v0 = (g.1 j k).im
    simp

lemma mapHom_insertInfMat_ne {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 v : InfinitePlace ℚ) (hv : v ≠ v0) (g : MatU n ε v0.Completion) :
    MatU.mapHom hε (infPlaceAlgHom v).toRingHom (insertInfMat hε v0 g) =
      1 := by
  apply Subtype.ext; ext j k
  rw [MatU.one_val_gen]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.one_apply_eq]; apply RI.ext
    · show (insertInfRing v0 (g.1 j j).re (if j = j then 1 else 0)).1 v = 1; simp [hv]
    · show (insertInfRing v0 (g.1 j j).im 0).1 v = 0; simp [hv]
  · simp only [Matrix.one_apply_ne hjk]; apply RI.ext
    · show (insertInfRing v0 (g.1 j k).re (if j = k then 1 else 0)).1 v = 0; simp [hv, hjk]
    · show (insertInfRing v0 (g.1 j k).im 0).1 v = 0; simp [hv]

lemma mapHom_insertInfMat_fin {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : InfinitePlace ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (g : MatU n ε v0.Completion) :
    MatU.mapHom hε (finPlaceAlgHom v).toRingHom (insertInfMat hε v0 g) =
      1 := by
  apply Subtype.ext; ext j k
  rw [MatU.one_val_gen]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.one_apply_eq]; apply RI.ext
    · show (insertInfRing v0 (g.1 j j).re (if j = j then 1 else 0)).2 v = 1; simp
    · show (insertInfRing v0 (g.1 j j).im 0).2 v = 0; simp
  · simp only [Matrix.one_apply_ne hjk]; apply RI.ext
    · show (insertInfRing v0 (g.1 j k).re (if j = k then 1 else 0)).2 v = 0; simp [hjk]
    · show (insertInfRing v0 (g.1 j k).im 0).2 v = 0; simp

noncomputable def insertFinMat {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (_hε : ∀ j, ε j * ε j = 1)
    (v0 : HeightOneSpectrum (𝓞 ℚ)) :
MatU n ε (v0.adicCompletion ℚ) →* MatU n ε AdeleQ := by
  classical
  let mkM : Matrix (Fin n) (Fin n) (RI (v0.adicCompletion ℚ)) →
      Matrix (Fin n) (Fin n) (RI AdeleQ) :=
    fun M => Matrix.of fun j k =>
      ⟨insertFinRing v0 (M j k).re (if j = k then 1 else 0),
       insertFinRing v0 (M j k).im 0⟩
  have hext : ∀ a b : AdeleQ,
      (∀ v : InfinitePlace ℚ, a.1 v = b.1 v) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ), a.2 v = b.2 v) → a = b := fun a b h1 h2 =>
    Prod.ext (funext h1) (DFunLike.ext _ _ h2)
  have hri_ext : ∀ z w : RI AdeleQ,
      (∀ v : InfinitePlace ℚ,
        RI.mapRingHom (infPlaceAlgHom v).toRingHom z =
          RI.mapRingHom (infPlaceAlgHom v).toRingHom w) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        RI.mapRingHom (finPlaceAlgHom v).toRingHom z =
          RI.mapRingHom (finPlaceAlgHom v).toRingHom w) → z = w := fun z w h1 h2 =>
    RI.ext (hext _ _ (fun v => congrArg RI.re (h1 v)) (fun v => congrArg RI.re (h2 v)))
           (hext _ _ (fun v => congrArg RI.im (h1 v)) (fun v => congrArg RI.im (h2 v)))
  have hproj_fin : ∀ (M : Matrix (Fin n) (Fin n) (RI (v0.adicCompletion ℚ)))
      (v : HeightOneSpectrum (𝓞 ℚ)),
      (mkM M).map (RI.mapRingHom (finPlaceAlgHom v).toRingHom) =
        if h : v = v0 then h ▸ M else 1 := by
    intro M v; ext j k
    by_cases hv : v = v0
    · subst hv; apply RI.ext <;> simp [mkM]
    · by_cases hjk : j = k
      · subst hjk; apply RI.ext <;> (simp [mkM, hv]; try rfl)
      · apply RI.ext <;> simp [mkM, hv, hjk, Matrix.one_apply_ne hjk]
  have hproj_inf : ∀ (M : Matrix (Fin n) (Fin n) (RI (v0.adicCompletion ℚ)))
      (v : InfinitePlace ℚ),
      (mkM M).map (RI.mapRingHom (infPlaceAlgHom v).toRingHom) = 1 := by
    intro M v; ext j k
    by_cases hjk : j = k
    · subst hjk; apply RI.ext <;> (simp [mkM]; try rfl)
    · apply RI.ext <;> simp [mkM, hjk, Matrix.one_apply_ne hjk]
  have hmk_mul : ∀ A B, mkM (A * B) = mkM A * mkM B := by
    intro A B; ext j k; apply hri_ext
    · intro v
      have := congr_fun (congr_fun (hproj_inf (A * B) v) j) k
      simp only [Matrix.map_apply] at this; rw [this]
      symm; change ((mkM A * mkM B).map (RI.mapRingHom (infPlaceAlgHom v).toRingHom)) j k = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hproj_inf, hproj_inf, mul_one]
    · intro v
      have := congr_fun (congr_fun (hproj_fin (A * B) v) j) k
      simp only [Matrix.map_apply] at this; rw [this]
      symm; change ((mkM A * mkM B).map (RI.mapRingHom (finPlaceAlgHom v).toRingHom)) j k = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hproj_fin, hproj_fin]
      by_cases hv : v = v0
      · subst hv; simp
      · simp [hv]
  have hmk_one : mkM 1 = 1 := by
    ext j k; apply hri_ext
    · intro v
      have h1 := congr_fun (congr_fun (hproj_inf 1 v) j) k
      simp only [Matrix.map_apply] at h1; rw [h1]
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.one_apply_eq]; exact (map_one _).symm
      · simp [Matrix.one_apply_ne hjk]
    · intro v
      have hif : (if h : v = v0 then h ▸ (1 : Matrix (Fin n) (Fin n) (RI (v0.adicCompletion ℚ))) else 1) =
          (1 : Matrix (Fin n) (Fin n) (RI (v.adicCompletion ℚ))) := by
        by_cases hv : v = v0
        · subst hv; simp
        · exact dif_neg hv
      have h1 := congr_fun (congr_fun (hproj_fin 1 v) j) k
      simp only [Matrix.map_apply, hif] at h1; rw [h1]
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.one_apply_eq]; exact (map_one _).symm
      · simp [Matrix.one_apply_ne hjk]
  have hmem : ∀ g : MatU n ε (v0.adicCompletion ℚ),
      conjTrans (mkM g.1) * etaSign (fun j => (ε j : AdeleQ)) * mkM g.1 =
        etaSign (fun j => (ε j : AdeleQ)) ∧
      mkM g.1 * etaSign (fun j => (ε j : AdeleQ)) * conjTrans (mkM g.1) =
        etaSign (fun j => (ε j : AdeleQ)) := by
    intro g
    have hcheck : ∀ {S : Type} [CommRing S] (φ : AdeleQ →+* S)
        (hM : (mkM g.1).map (RI.mapRingHom φ) = 1 ∨
          (conjTrans ((mkM g.1).map (RI.mapRingHom φ)) * etaSign (fun j => (ε j : S)) *
            ((mkM g.1).map (RI.mapRingHom φ)) = etaSign (fun j => (ε j : S)) ∧
           ((mkM g.1).map (RI.mapRingHom φ)) * etaSign (fun j => (ε j : S)) *
            conjTrans ((mkM g.1).map (RI.mapRingHom φ)) = etaSign (fun j => (ε j : S))))
        (j k : Fin n),
        RI.mapRingHom φ ((conjTrans (mkM g.1) * etaSign (fun l => (ε l : AdeleQ)) * mkM g.1) j k) =
          RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) ∧
        RI.mapRingHom φ ((mkM g.1 * etaSign (fun l => (ε l : AdeleQ)) * conjTrans (mkM g.1)) j k) =
          RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) := by
      intro S _ φ hM j k
      have heta : (etaSign (fun l => (ε l : AdeleQ))).map (RI.mapRingHom φ) =
          etaSign (fun l => (ε l : S)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [etaSign]; exact RI.ext (map_intCast φ _) (map_zero φ)
        · simp [etaSign, Matrix.diagonal_apply_ne _ hab]
      have hct : (conjTrans (mkM g.1)).map (RI.mapRingHom φ) =
          conjTrans ((mkM g.1).map (RI.mapRingHom φ)) := by ext a b; simp
      have hrewrite : ∀ X Y Z : Matrix (Fin n) (Fin n) (RI AdeleQ),
          RI.mapRingHom φ ((X * Y * Z) j k) =
            (X.map (RI.mapRingHom φ) * Y.map (RI.mapRingHom φ) * Z.map (RI.mapRingHom φ)) j k := by
        intro X Y Z
        change (RingHom.mapMatrix (RI.mapRingHom φ) (X * Y * Z)) j k = _
        rw [map_mul, map_mul]; rfl
      rw [hrewrite, hrewrite, hct, heta]
      have heta_jk : RI.mapRingHom φ (etaSign (fun l => (ε l : AdeleQ)) j k) =
          etaSign (fun l => (ε l : S)) j k := by
        rw [← heta]; rfl
      rw [heta_jk]
      rcases hM with h1 | ⟨hl, hr⟩
      · rw [h1, conjTrans_one, one_mul, mul_one]; exact ⟨rfl, rfl⟩
      · exact ⟨congr_fun (congr_fun hl j) k, congr_fun (congr_fun hr j) k⟩
    constructor <;> (ext j k; apply hri_ext)
    · intro v; refine (hcheck (infPlaceAlgHom v).toRingHom ?_ j k).1
      rw [hproj_inf]; exact Or.inl rfl
    · intro v; refine (hcheck (finPlaceAlgHom v).toRingHom ?_ j k).1
      rw [hproj_fin]; by_cases hv : v = v0
      · subst hv; rw [dif_pos rfl]; exact Or.inr g.2
      · rw [dif_neg hv]; exact Or.inl rfl
    · intro v; refine (hcheck (infPlaceAlgHom v).toRingHom ?_ j k).2
      rw [hproj_inf]; exact Or.inl rfl
    · intro v; refine (hcheck (finPlaceAlgHom v).toRingHom ?_ j k).2
      rw [hproj_fin]; by_cases hv : v = v0
      · subst hv; rw [dif_pos rfl]; exact Or.inr g.2
      · rw [dif_neg hv]; exact Or.inl rfl
  exact
    { toFun := fun g => ⟨mkM g.1, hmem g⟩
      map_one' := Subtype.ext hmk_one
      map_mul' := fun a b => Subtype.ext (hmk_mul a.1 b.1) }

lemma continuous_insertFinMat {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : HeightOneSpectrum (𝓞 ℚ)) :
    Continuous (insertFinMat hε v0) :=
  continuous_matU_mk (continuous_pi fun j => continuous_pi fun k =>
    RI.continuous_iff.mpr
      ⟨(continuous_insertFinRing v0 _).comp
        (RI.continuous_re.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val))),
       (continuous_insertFinRing v0 0).comp
        (RI.continuous_im.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val)))⟩)

lemma mapHom_insertFinMat_same {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : HeightOneSpectrum (𝓞 ℚ)) (g : MatU n ε (v0.adicCompletion ℚ)) :
    MatU.mapHom hε (finPlaceAlgHom v0).toRingHom (insertFinMat hε v0 g) = g := by
  apply Subtype.ext; ext j k; apply RI.ext
  · change (insertFinRing v0 (g.1 j k).re (if j = k then 1 else 0)).2 v0 = (g.1 j k).re
    simp
  · change (insertFinRing v0 (g.1 j k).im 0).2 v0 = (g.1 j k).im
    simp

lemma mapHom_insertFinMat_ne {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ v0) (g : MatU n ε (v0.adicCompletion ℚ)) :
    MatU.mapHom hε (finPlaceAlgHom v).toRingHom (insertFinMat hε v0 g) =
      1 := by
  apply Subtype.ext; ext j k
  rw [MatU.one_val_gen]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.one_apply_eq]; apply RI.ext
    · show (insertFinRing v0 (g.1 j j).re (if j = j then 1 else 0)).2 v = 1; simp [hv]
    · show (insertFinRing v0 (g.1 j j).im 0).2 v = 0; simp [hv]
  · simp only [Matrix.one_apply_ne hjk]; apply RI.ext
    · show (insertFinRing v0 (g.1 j k).re (if j = k then 1 else 0)).2 v = 0; simp [hv, hjk]
    · show (insertFinRing v0 (g.1 j k).im 0).2 v = 0; simp [hv]

lemma mapHom_insertFinMat_inf {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε] (hε : ∀ j, ε j * ε j = 1)
    (v0 : HeightOneSpectrum (𝓞 ℚ)) (v : InfinitePlace ℚ)
    (g : MatU n ε (v0.adicCompletion ℚ)) :
    MatU.mapHom hε (infPlaceAlgHom v).toRingHom (insertFinMat hε v0 g) =
      1 := by
  apply Subtype.ext; ext j k
  rw [MatU.one_val_gen]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.one_apply_eq]; apply RI.ext
    · show (insertFinRing v0 (g.1 j j).re (if j = j then 1 else 0)).1 v = 1; simp
    · show (insertFinRing v0 (g.1 j j).im 0).1 v = 0; simp
  · simp only [Matrix.one_apply_ne hjk]; apply RI.ext
    · show (insertFinRing v0 (g.1 j k).re (if j = k then 1 else 0)).1 v = 0; simp [hjk]
    · show (insertFinRing v0 (g.1 j k).im 0).1 v = 0; simp

@[simp] lemma insertInfMat_val {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (v0 : InfinitePlace ℚ) (g : MatU n ε v0.Completion) (j k : Fin n) :
    (insertInfMat hε v0 g).1 j k =
      ⟨insertInfRing v0 (g.1 j k).re (if j = k then 1 else 0),
       insertInfRing v0 (g.1 j k).im 0⟩ := rfl

@[simp] lemma insertFinMat_val {n : ℕ} {ε : Fin n → ℤ} [UnitSign ε]
    (hε : ∀ j, ε j * ε j = 1) (v0 : HeightOneSpectrum (𝓞 ℚ))
    (g : MatU n ε (v0.adicCompletion ℚ)) (j k : Fin n) :
    (insertFinMat hε v0 g).1 j k =
      ⟨insertFinRing v0 (g.1 j k).re (if j = k then 1 else 0),
       insertFinRing v0 (g.1 j k).im 0⟩ := rfl

lemma insertInfRing_zero (v0 : InfinitePlace ℚ) : insertInfRing v0 0 0 = 0 :=
  Prod.ext (funext fun v => by
    by_cases hv : v = v0
    · subst hv; exact insertInfRing_fst_same v 0 0
    · exact (insertInfRing_fst_ne v0 v hv 0 0).trans (map_zero _)) rfl

lemma insertInfRing_one (v0 : InfinitePlace ℚ) : insertInfRing v0 1 1 = 1 :=
  Prod.ext (funext fun v => by
    by_cases hv : v = v0
    · subst hv; exact insertInfRing_fst_same v 1 1
    · exact (insertInfRing_fst_ne v0 v hv 1 1).trans (map_one _)) rfl

lemma insertFinRing_zero (v0 : HeightOneSpectrum (𝓞 ℚ)) : insertFinRing v0 0 0 = 0 :=
  Prod.ext rfl (DFunLike.ext _ _ fun v => by
    by_cases hv : v = v0
    · subst hv; exact insertFinRing_snd_same v 0 0
    · exact (insertFinRing_snd_ne v0 v hv 0 0).trans (map_zero _))

lemma insertFinRing_one (v0 : HeightOneSpectrum (𝓞 ℚ)) : insertFinRing v0 1 1 = 1 :=
  Prod.ext rfl (DFunLike.ext _ _ fun v => by
    by_cases hv : v = v0
    · subst hv; exact insertFinRing_snd_same v 1 1
    · exact (insertFinRing_snd_ne v0 v hv 1 1).trans (map_one _))

lemma insertInfMat_blockDiag1 (v0 : InfinitePlace ℚ) (g : MatU2 v0.Completion) :
    insertInfMat eps3_sq v0 (blockDiag1 g) = blockDiag1 (insertInfMat eps2_sq v0 g) := by
  apply Subtype.ext; ext j k
  fin_cases j <;> fin_cases k <;> apply RI.ext <;>
    simp [blockDiag1_val, blockDiag1Raw, insertInfRing_zero, insertInfRing_one]

lemma insertFinMat_blockDiag1 (v0 : HeightOneSpectrum (𝓞 ℚ))
    (g : MatU2 (v0.adicCompletion ℚ)) :
    insertFinMat eps3_sq v0 (blockDiag1 g) = blockDiag1 (insertFinMat eps2_sq v0 g) := by
  apply Subtype.ext; ext j k
  fin_cases j <;> fin_cases k <;> apply RI.ext <;>
    simp [blockDiag1_val, blockDiag1Raw, insertFinRing_zero, insertFinRing_one]

/-! #### Defining local compact subgroups `kPrimeFin v` and global `K'` -/

noncomputable def place2 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

noncomputable def place5 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, Nat.prime_five⟩

noncomputable def matU2RingHomeo {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] [TopologicalSpace R] [TopologicalSpace S] (φ : R ≃A[ℚ] S) :
    MatU2 R ≃* MatU2 S where
  toFun := MatU.mapHom eps2_sq φ.toRingHom
  invFun := MatU.mapHom eps2_sq φ.symm.toRingHom
  left_inv g := Subtype.ext (by
    ext j k; exact RI.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _))
  right_inv g := Subtype.ext (by
    ext j k; exact RI.ext (φ.apply_symm_apply _) (φ.apply_symm_apply _))
  map_mul' := map_mul _

lemma isMaximalCompact_comap_ringHomeo {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] [TopologicalSpace R] [TopologicalSpace S] (φ : R ≃A[ℚ] S)
    {K : Subgroup (MatU2 S)} (hK : IsMaximalCompact instTopMatU K) :
    IsMaximalCompact instTopMatU (K.comap (matU2RingHomeo φ).toMonoidHom) := by
  have hf : Continuous (matU2RingHomeo φ) := MatU.continuous_mapHom eps2_sq φ.continuous
  have hg : Continuous (matU2RingHomeo φ).symm := MatU.continuous_mapHom eps2_sq φ.symm.continuous
  have heq : (K.comap (matU2RingHomeo φ).toMonoidHom : Set (MatU2 R)) =
      (matU2RingHomeo φ).symm '' (K : Set (MatU2 S)) := by
    ext x; constructor
    · intro hx; exact ⟨matU2RingHomeo φ x, hx, (matU2RingHomeo φ).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; change matU2RingHomeo φ ((matU2RingHomeo φ).symm y) ∈ K
      simpa using hy
  refine ⟨heq ▸ hK.1.image hg, fun L hL hle => le_antisymm (fun x hx => ?_) hle⟩
  have h1 : K ≤ L.map (matU2RingHomeo φ).toMonoidHom := fun y hy =>
    ⟨(matU2RingHomeo φ).symm y, hle (by change matU2RingHomeo φ _ ∈ K; simpa using hy),
      (matU2RingHomeo φ).apply_symm_apply y⟩
  have h2 := hK.2 (L.map (matU2RingHomeo φ).toMonoidHom) (hL.image hf) h1
  change matU2RingHomeo φ x ∈ K
  rw [← h2]; exact ⟨x, hx, rfl⟩

noncomputable def kPrimeFinMat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Subgroup (MatU2 (v.adicCompletion ℚ)) := by
  classical
  exact
    if hv5 : v = place5 then
        hv5 ▸ k5Prime.comap
        (matU2RingHomeo (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨5, Nat.prime_five⟩).symm).toMonoidHom
    else if hv2 : v = place2 then
      hv2 ▸ exists_maxCompact_u2_two.choose.comap
        (matU2RingHomeo (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm).toMonoidHom
    else
      let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
      let _ : Fact p.1.Prime := ⟨p.2⟩
      (u2Int p.1).comap
        (matU2RingHomeo (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)).toMonoidHom

lemma isMaximalCompact_kPrimeFinMat (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsMaximalCompact instTopMatU (kPrimeFinMat v) := by
  classical
  unfold kPrimeFinMat
  split_ifs with hv5 hv2
  · subst hv5
    exact isMaximalCompact_comap_ringHomeo _ isMaximalCompact_k5Prime
  · subst hv2
    exact isMaximalCompact_comap_ringHomeo _ exists_maxCompact_u2_two.choose_spec
  · let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).1 ≠ 2 := fun h =>
      hv2 ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
        ((Subtype.ext h).trans ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _).symm))
    exact isMaximalCompact_comap_ringHomeo (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)
      (isMaximalCompact_u2Int_of_odd hp2)

lemma kPrimeFinMat_place5 :
    kPrimeFinMat place5 = k5Prime.comap
      (matU2RingHomeo (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨5, Nat.prime_five⟩).symm).toMonoidHom := by
  unfold kPrimeFinMat; exact dif_pos rfl

lemma kPrimeFinMat_int_of_ne (v : HeightOneSpectrum (𝓞 ℚ))
    (hv5 : v ≠ place5) (hv2 : v ≠ place2) (g : MatU2 (v.adicCompletion ℚ)) :
    g ∈ kPrimeFinMat v →
      ∀ j k : Fin 2, (g.1 j k).re ∈ v.adicCompletionIntegers ℚ ∧
        (g.1 j k).im ∈ v.adicCompletionIntegers ℚ := by
  classical
  intro hg j k
  unfold kPrimeFinMat at hg; rw [dif_neg hv5, dif_neg hv2] at hg
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have hmem : ∀ x : v.adicCompletion ℚ,
      ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v x‖ ≤ 1 →
      x ∈ v.adicCompletionIntegers ℚ := by
    intro x hx
    have hx' : Rat.HeightOneSpectrum.adicCompletion.padicEquiv v x ∈
        {y : ℚ_[Rat.HeightOneSpectrum.primesEquiv v] | ‖y‖ ≤ 1} := hx
    obtain ⟨y, hy, hyx⟩ := hbij.2.2 hx'
    have heq : y = x := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm_apply_apply y ▸ (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm_apply_apply x ▸ congrArg (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm hyx
    rwa [← heq]
  exact ⟨hmem _ (hg j k).1, hmem _ (hg j k).2⟩

noncomputable def kPrimeMat : Subgroup (MatU2 AdeleQ) where
  carrier := {g | ∀ v : HeightOneSpectrum (𝓞 ℚ),
    MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom g ∈ kPrimeFinMat v}
  one_mem' v := by rw [map_one]; exact (kPrimeFinMat v).one_mem
  mul_mem' ha hb v := by rw [map_mul]; exact (kPrimeFinMat v).mul_mem (ha v) (hb v)
  inv_mem' ha v := by rw [map_inv]; exact (kPrimeFinMat v).inv_mem (ha v)

instance : T2Space AdeleQ := by
  have hinj : Function.Injective
      (fun a : AdeleQ => (fun v : InfinitePlace ℚ => a.1 v,
        fun v : HeightOneSpectrum (𝓞 ℚ) => a.2 v)) :=
    fun a b h => Prod.ext (_root_.funext fun v => congr_fun (congrArg Prod.fst h) v)
      (DFunLike.ext _ _ fun v => congr_fun (congrArg Prod.snd h) v)
  have hcont : Continuous
      (fun a : AdeleQ => (fun v : InfinitePlace ℚ => a.1 v,
        fun v : HeightOneSpectrum (𝓞 ℚ) => a.2 v)) :=
    Continuous.prodMk (continuous_pi fun v => (continuous_apply v).comp continuous_fst)
      (continuous_pi fun v => (RestrictedProduct.continuous_eval v).comp continuous_snd)
  exact T2Space.of_injective_continuous hinj hcont

lemma isMaximalCompact_kPrimeMat :
    IsMaximalCompact instTopMatU kPrimeMat := by
  classical
  have hfin_box : ∀ (C : ∀ v : HeightOneSpectrum (𝓞 ℚ), Set (v.adicCompletion ℚ)),
      (∀ v, IsCompact (C v)) →
      (∀ v, v ≠ place5 → v ≠ place2 → C v = (v.adicCompletionIntegers ℚ : Set _)) →
      IsCompact {a : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v, a v ∈ C v} := by
    intro C hCc hCint
    let S : Set (HeightOneSpectrum (𝓞 ℚ)) := ({place5, place2} : Set _)ᶜ
    have hS : Filter.cofinite ≤ Filter.principal S := by
      rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
      exact (Set.finite_singleton place2).insert place5
    let RP := RestrictedProduct (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
      (fun v : HeightOneSpectrum (𝓞 ℚ) => (v.adicCompletionIntegers ℚ : Set _)) (Filter.principal S)
    let Q : Set (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletion ℚ) := Set.univ.pi C
    have hQc : IsCompact Q := isCompact_univ_pi hCc
    have hsub : Q ⊆ Set.range ((↑) : RP → ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletion ℚ) := by
      rintro f hf; refine ⟨⟨f, Filter.mem_principal.mpr fun v hv => ?_⟩, rfl⟩
      have hv5 : v ≠ place5 := fun h => hv (Or.inl h)
      have hv2 : v ≠ place2 := fun h => hv (Or.inr h)
      have hfv : f v ∈ C v := hf v trivial
      rwa [hCint v hv5 hv2] at hfv
    have hpre : IsCompact (((↑) : RP → ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletion ℚ) ⁻¹' Q) :=
      (RestrictedProduct.isEmbedding_coe_of_principal.isInducing.isCompact_preimage' hQc hsub)
    have himg : {a : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v, a v ∈ C v} =
        RestrictedProduct.inclusion _ _ hS '' (((↑) : RP → ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletion ℚ) ⁻¹' Q) := by
      ext a; constructor
      · intro ha
        refine ⟨⟨fun v => a v, Filter.mem_principal.mpr fun v hv => ?_⟩,
          fun v _ => ha v, rfl⟩
        have h5 : v ≠ place5 := fun h => hv (Or.inl h)
        have h2 : v ≠ place2 := fun h => hv (Or.inr h)
        have hav : a v ∈ C v := ha v
        rwa [hCint v h5 h2] at hav
      · rintro ⟨b, hb, rfl⟩ v; exact hb v trivial
    rw [himg]
    exact hpre.image (RestrictedProduct.continuous_inclusion hS)
  have hcomp_entry : ∃ Kentry : Set AdeleQ, IsCompact Kentry ∧
      ∀ g ∈ kPrimeMat, ∀ j k : Fin 2, (g.1 j k).re ∈ Kentry ∧ (g.1 j k).im ∈ Kentry := by
    let Cinf : ∀ v : InfinitePlace ℚ, Set v.Completion := fun v =>
      (⋃ j : Fin 2, ⋃ k : Fin 2,
        ((fun g : MatU2 v.Completion => (g.1 j k).re) '' (Set.univ : Set _)) ∪
        ((fun g : MatU2 v.Completion => (g.1 j k).im) '' (Set.univ : Set _)))
    have hCinf : ∀ v, IsCompact (Cinf v) := fun v => by
      have htop := (isMaximalCompact_matU2_inf v).1
      exact isCompact_iUnion fun j => isCompact_iUnion fun k =>
        (htop.image (RI.continuous_re.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val)))).union
        (htop.image (RI.continuous_im.comp ((continuous_apply k).comp
          ((continuous_apply j).comp continuous_matU_val))))
    let Cfin : ∀ v : HeightOneSpectrum (𝓞 ℚ), Set (v.adicCompletion ℚ) := fun v =>
      if v ≠ place5 ∧ v ≠ place2 then (v.adicCompletionIntegers ℚ : Set _)
      else ⋃ j : Fin 2, ⋃ k : Fin 2,
        ((fun g : MatU2 (v.adicCompletion ℚ) => (g.1 j k).re) '' (kPrimeFinMat v : Set _)) ∪
        ((fun g : MatU2 (v.adicCompletion ℚ) => (g.1 j k).im) '' (kPrimeFinMat v : Set _))
    have hCfin : ∀ v, IsCompact (Cfin v) := fun v => by
      dsimp only [Cfin]
      split_ifs with hv
      · let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
          ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
        have heq_int : (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) =
            (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm ''
              Metric.closedBall (0 : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) 1 := by
          have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
          ext x; constructor
          · intro hx
            refine ⟨Rat.HeightOneSpectrum.adicCompletion.padicEquiv v x, ?_,
              (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm_apply_apply x⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hb.1 hx
          · rintro ⟨y, hy, rfl⟩
            have hy' : y ∈ {z : ℚ_[Rat.HeightOneSpectrum.primesEquiv v] | ‖z‖ ≤ 1} := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy
            obtain ⟨x, hx, hxy⟩ := hb.2.2 hy'
            have : (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm y = x :=
              (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective (by simpa using hxy.symm)
            rwa [this]
        rw [heq_int]
        exact (isCompact_closedBall 0 1).image
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.continuous
      · have hkv := (isMaximalCompact_kPrimeFinMat v).1
        exact isCompact_iUnion fun j => isCompact_iUnion fun k =>
          (hkv.image (RI.continuous_re.comp ((continuous_apply k).comp
            ((continuous_apply j).comp continuous_matU_val)))).union
          (hkv.image (RI.continuous_im.comp ((continuous_apply k).comp
            ((continuous_apply j).comp continuous_matU_val))))
    refine ⟨(Set.univ.pi Cinf) ×ˢ {a : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v, a v ∈ Cfin v},
      (isCompact_univ_pi hCinf).prod (hfin_box Cfin hCfin fun v h5 h2 => if_pos ⟨h5, h2⟩),
      fun g hg j k => ⟨⟨fun v _ => ?_, fun v => ?_⟩, ⟨fun v _ => ?_, fun v => ?_⟩⟩⟩
    · exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Or.inl
        ⟨MatU.mapHom eps2_sq (infPlaceAlgHom v).toRingHom g, trivial, rfl⟩⟩⟩
    · dsimp only [Cfin]; split_ifs with hv
      · exact (kPrimeFinMat_int_of_ne v hv.1 hv.2 _ (hg v) j k).1
      · exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Or.inl
          ⟨MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom g, hg v, rfl⟩⟩⟩
    · exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Or.inr
        ⟨MatU.mapHom eps2_sq (infPlaceAlgHom v).toRingHom g, trivial, rfl⟩⟩⟩
    · dsimp only [Cfin]; split_ifs with hv
      · exact (kPrimeFinMat_int_of_ne v hv.1 hv.2 _ (hg v) j k).2
      · exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Or.inr
          ⟨MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom g, hg v, rfl⟩⟩⟩
  obtain ⟨Kentry, hKc, hKmem⟩ := hcomp_entry
  have hKri : IsCompact {z : RI AdeleQ | z.re ∈ Kentry ∧ z.im ∈ Kentry} := by
    have he : AdeleQ × AdeleQ ≃ₜ RI AdeleQ :=
      { toFun := fun q => ⟨q.1, q.2⟩
        invFun := fun z => (z.re, z.im)
        left_inv := fun _ => rfl
        right_inv := fun z => RI.ext rfl rfl
        continuous_toFun := RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩
        continuous_invFun := continuous_induced_dom }
    have : {z : RI AdeleQ | z.re ∈ Kentry ∧ z.im ∈ Kentry} =
        (fun q : AdeleQ × AdeleQ => (⟨q.1, q.2⟩ : RI AdeleQ)) '' (Kentry ×ˢ Kentry) := by
      ext z; exact ⟨fun hz => ⟨(z.re, z.im), hz, RI.ext rfl rfl⟩,
        fun ⟨⟨_, _⟩, h, rfl⟩ => h⟩
    rw [this]; exact (hKc.prod hKc).image (RI.continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩)
  let bigMat : Set (Matrix (Fin 2) (Fin 2) (RI AdeleQ)) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => {z : RI AdeleQ | z.re ∈ Kentry ∧ z.im ∈ Kentry}
  have hbigMat : IsCompact bigMat := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hKri
  have hfin_cont : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Continuous (finPlaceAlgHom v : AdeleQ → v.adicCompletion ℚ) := fun v =>
    (RestrictedProduct.continuous_eval v).comp continuous_snd
  have hcl_k : IsClosed (kPrimeMat : Set (MatU2 AdeleQ)) := by
    have : (kPrimeMat : Set (MatU2 AdeleQ)) = ⋂ v : HeightOneSpectrum (𝓞 ℚ),
        (MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom) ⁻¹' (kPrimeFinMat v : Set _) := by
      ext g; simp [kPrimeMat]
    rw [this]
    exact isClosed_iInter fun v =>
      (isMaximalCompact_kPrimeFinMat v).1.isClosed.preimage
        (MatU.continuous_mapHom eps2_sq (hfin_cont v))
  have hcl_U : IsClosed {M : Matrix (Fin 2) (Fin 2) (RI AdeleQ) |
      conjTrans M * etaSign (fun j => (eps2 j : AdeleQ)) * M =
        etaSign (fun j => (eps2 j : AdeleQ)) ∧
      M * etaSign (fun j => (eps2 j : AdeleQ)) * conjTrans M =
        etaSign (fun j => (eps2 j : AdeleQ))} := by
    have hct : Continuous (conjTrans : Matrix (Fin 2) (Fin 2) (RI AdeleQ) → _) :=
      continuous_pi fun j => continuous_pi fun k =>
        continuous_conjRI.comp ((continuous_apply j).comp (continuous_apply k))
    exact (isClosed_eq ((hct.matrix_mul continuous_const).matrix_mul continuous_id)
      continuous_const).inter
      (isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul hct) continuous_const)
  have hK_comp : IsCompact (kPrimeMat : Set (MatU2 AdeleQ)) := by
    have hboxU : IsCompact {g : MatU2 AdeleQ | g.1 ∈ bigMat} := by
      refine isInducing_matU_val.isCompact_iff.mpr ?_
      have himg : (Subtype.val : MatU2 AdeleQ → _) '' {g : MatU2 AdeleQ | g.1 ∈ bigMat} =
          bigMat ∩ {M | conjTrans M * etaSign (fun j => (eps2 j : AdeleQ)) * M =
              etaSign (fun j => (eps2 j : AdeleQ)) ∧
            M * etaSign (fun j => (eps2 j : AdeleQ)) * conjTrans M =
              etaSign (fun j => (eps2 j : AdeleQ))} := by
        ext M; exact ⟨fun ⟨g, hg, h⟩ => h ▸ ⟨hg, g.2⟩, fun ⟨h1, h2⟩ => ⟨⟨M, h2⟩, h1, rfl⟩⟩
      exact himg.symm ▸ hbigMat.inter_right hcl_U
    exact hboxU.of_isClosed_subset hcl_k fun g hg j _ k _ => hKmem g hg j k
  refine ⟨hK_comp, fun L hL hle => le_antisymm (fun g hg v => ?_) hle⟩
  let pv := MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom
  have hsub : kPrimeFinMat v ≤ L.map pv := by
    intro x hx
    have hins : insertFinMat eps2_sq v x ∈ kPrimeMat := by
      intro w
      by_cases hw : w = v
      · subst hw; rwa [mapHom_insertFinMat_same]
      · rw [mapHom_insertFinMat_ne eps2_sq v w hw]; exact (kPrimeFinMat w).one_mem
    exact ⟨insertFinMat eps2_sq v x, hle hins, mapHom_insertFinMat_same eps2_sq v x⟩
  have heq := (isMaximalCompact_kPrimeFinMat v).2 (L.map pv)
    (hL.image (MatU.continuous_mapHom eps2_sq (hfin_cont v))) hsub
  rw [← heq]; exact ⟨g, hg, rfl⟩

noncomputable def kPrime : Subgroup (UnitaryPoints (F := ℚ) formB' AdeleQ) :=
  kPrimeMat.comap (u2Equiv AdeleQ).toMonoidHom

def flagPrime : MaxIsotropicFlag formB' where
  rank := 0
  space := Fin.elim0
  mono i := Fin.elim0 i
  finrank_eq i := Fin.elim0 i
  isotropic i := Fin.elim0 i
  maximal v hvv _ := Or.inl <| by
    have hv0 : v.1 0 = 0 := (mem_Vprime_iff v.1).mp v.2
    have h0 : formB v.1 v.1 = 0 := hvv
    rw [formB_apply] at h0
    have hr := congrArg QI.re h0
    simp only [hv0, zero_mul, zero_sub, QI.sub_re, QI.neg_re, QI.mul_re,
      conjQI_re, conjQI_im, mul_neg, sub_neg_eq_add, QI.zero_re] at hr
    have s1 := sq_nonneg (v.1 1).re
    have s2 := sq_nonneg (v.1 1).im
    have s3 := sq_nonneg (v.1 2).re
    have s4 := sq_nonneg (v.1 2).im
    have h1 : v.1 1 = 0 := QI.eq_zero_of_normSq (by linarith)
    have h2 : v.1 2 = 0 := QI.eq_zero_of_normSq (by linarith)
    apply Subtype.ext; ext i; fin_cases i <;> simp [hv0, h1, h2]

def splitPrime : HyperbolicSplitting flagPrime where
  x := Fin.elim0
  y := Fin.elim0
  hx_iso i := Fin.elim0 i
  hy_iso i := Fin.elim0 i
  hxy i := Fin.elim0 i
  span_eq i := Fin.elim0 i

lemma isGoodMaximalCompact_kPrime :
    IsGoodMaximalCompact (F := ℚ) formB' splitPrime kPrime := by
  let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB' AdeleQ) :=
    unitaryTopology (F := ℚ) formB' AdeleQ
  have hmax : IsMaximalCompact (unitaryTopology (F := ℚ) formB' AdeleQ) kPrime := by
    let H := u2Homeo AdeleQ
    have hEq : (kPrime : Set _) = H.symm '' (kPrimeMat : Set _) := by
      ext g; constructor
      · intro hg; exact ⟨H g, hg, H.symm_apply_apply g⟩
      · rintro ⟨m, hm, rfl⟩
        have : u2Equiv AdeleQ (H.symm m) = m := H.apply_symm_apply m
        change u2Equiv AdeleQ (H.symm m) ∈ kPrimeMat; rwa [this]
    refine ⟨hEq ▸ isMaximalCompact_kPrimeMat.1.image H.symm.continuous,
      fun L hL hle => le_antisymm (fun g hg => ?_) hle⟩
    have hsub : kPrimeMat ≤ L.map (u2Equiv AdeleQ).toMonoidHom := fun m hm =>
      ⟨(u2Equiv AdeleQ).symm m, hle (by change u2Equiv AdeleQ _ ∈ kPrimeMat; simpa using hm),
        (u2Equiv AdeleQ).apply_symm_apply m⟩
    have heq := isMaximalCompact_kPrimeMat.2 (L.map (u2Equiv AdeleQ).toMonoidHom)
      (hL.image H.continuous) hsub
    change u2Equiv AdeleQ g ∈ kPrimeMat; rw [← heq]; exact ⟨g, hg, rfl⟩
  refine ⟨?_, hmax, ?_, ?_, ?_⟩
  · refine ⟨fun _ => ⊤,
      fun v => (kPrimeFinMat v).comap (u2Equiv (v.adicCompletion ℚ)).toMonoidHom, fun g => ?_⟩
    constructor
    · intro hg
      refine ⟨fun _ _ _ => trivial, fun v gv hgv => ?_⟩
      rw [projectsAlong_iff_mat vprimeEquiv eps2 eps2_sq formB' formB'_sum] at hgv
      change unitaryMatMulEquiv vprimeEquiv eps2 eps2_sq formB' formB'_sum _ gv ∈ kPrimeFinMat v
      rw [hgv]; exact hg v
    · rintro ⟨_, hfin⟩ v
      let gv := (u2Equiv (v.adicCompletion ℚ)).symm
        (MatU.mapHom eps2_sq (finPlaceAlgHom v).toRingHom (u2Equiv AdeleQ g))
      have hgv : ProjectsAlong (F := ℚ) formB' (finPlaceAlgHom v) g gv := by
        rw [projectsAlong_iff_mat vprimeEquiv eps2 eps2_sq formB' formB'_sum]
        exact (u2Equiv (v.adicCompletion ℚ)).apply_symm_apply _
      have := hfin v gv hgv
      change u2Equiv (v.adicCompletion ℚ) gv ∈ kPrimeFinMat v at this
      rwa [MulEquiv.apply_symm_apply] at this
  · intro g
    exact ⟨g, fun k _ => Fin.elim0 k, 1, kPrime.one_mem, (mul_one g).symm⟩
  · intro J g _ hg
    have hlev : stdLevi (F := ℚ) splitPrime J AdeleQ = ⊤ := by
      ext x; simp only [Subgroup.mem_top, iff_true]
      refine ⟨fun k _ => Fin.elim0 k, ?_⟩
      have hcb : centralBlock splitPrime J = ⊤ := by
        have h0 : (splitPrime.x '' {a : Fin flagPrime.rank | ∃ j ∈ J, a ≤ j} ∪
            splitPrime.y '' {a : Fin flagPrime.rank | ∃ j ∈ J, a ≤ j}) = ∅ := by
          ext u; simp only [Set.mem_union, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro (⟨a, -⟩ | ⟨a, -⟩) <;> exact Fin.elim0 a
        ext w; simp only [Submodule.mem_top, iff_true, centralBlock, mem_orthSubmodule_iff, h0,
          Submodule.span_empty, Submodule.mem_bot]; rintro _ rfl; exact map_zero _
      have htop : baseSubspace (F := ℚ) AdeleQ (⊤ : Submodule QI Vprime) = ⊤ := by
        simp [baseSubspace]
      rw [hcb]; exact ⟨by rw [htop]; exact le_top, by rw [htop]; exact le_top⟩
    have h1u : (1 : UnitaryPoints (F := ℚ) formB' AdeleQ) ∈
        stdUnipotentSet (F := ℚ) flagPrime J AdeleQ := by
      refine ⟨fun k _ => Fin.elim0 k, fun k _ => Fin.elim0 k, ?_, fun k _ => Fin.elim0 k⟩
      intro x _
      rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply]
      have h0 : (1 : UnitaryPoints (F := ℚ) formB' AdeleQ).1.val x - x = 0 := sub_self x
      rw [h0]; exact Submodule.zero_mem _
    exact ⟨g, hlev ▸ Subgroup.mem_top g, hg, 1, h1u, kPrime.one_mem, (mul_one g).symm⟩
  · intro J
    have hlev : stdLevi (F := ℚ) splitPrime J AdeleQ = ⊤ := by
      have hcb : centralBlock splitPrime J = ⊤ := by
        have h0 : (splitPrime.x '' {a : Fin flagPrime.rank | ∃ j ∈ J, a ≤ j} ∪
            splitPrime.y '' {a : Fin flagPrime.rank | ∃ j ∈ J, a ≤ j}) = ∅ := by
          ext u; simp only [Set.mem_union, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro (⟨a, -⟩ | ⟨a, -⟩) <;> exact Fin.elim0 a
        ext w; simp only [Submodule.mem_top, iff_true, centralBlock, mem_orthSubmodule_iff, h0,
          Submodule.span_empty, Submodule.mem_bot]; rintro _ rfl; exact map_zero _
      have htop : baseSubspace (F := ℚ) AdeleQ (⊤ : Submodule QI Vprime) = ⊤ := by
        simp [baseSubspace]
      ext x; refine ⟨fun _ => trivial, fun _ =>
        ⟨fun k _ => Fin.elim0 k, by rw [hcb]; exact ⟨by rw [htop]; exact le_top,
          by rw [htop]; exact le_top⟩⟩⟩
    refine ⟨?_, fun L hL hle => le_antisymm (fun x hx => ?_) hle⟩
    · have hind : Topology.IsInducing
          (Subtype.val : stdLevi (F := ℚ) splitPrime J AdeleQ → _) := ⟨rfl⟩
      rw [hind.isCompact_iff]
      have himg : (Subtype.val : stdLevi (F := ℚ) splitPrime J AdeleQ → _) ''
          (kPrime.subgroupOf (stdLevi (F := ℚ) splitPrime J AdeleQ) : Set _) = (kPrime : Set _) := by
        ext g; exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hg => ⟨⟨g, hlev ▸ Subgroup.mem_top g⟩, hg, rfl⟩⟩
      rw [himg]; exact hmax.1
    · have hsub : kPrime ≤ L.map (stdLevi (F := ℚ) splitPrime J AdeleQ).subtype := fun g hg =>
        ⟨⟨g, hlev ▸ trivial⟩, hle hg, rfl⟩
      have heq := hmax.2 _ (hL.image (@continuous_induced_dom _ _ Subtype.val (unitaryTopology (F := ℚ) formB' AdeleQ))) hsub
      have : x.1 ∈ kPrime := by rw [← heq]; exact ⟨x, hx, rfl⟩
      exact this

/-! ### Section 5. Flag of `U(V)`, Levi parametrization, and abelian compact extraction -/

def vecB1 : V3 := ![1, 1, 0]

abbrev flagMain : MaxIsotropicFlag formB where
  rank := 1
  space _ := Submodule.span QI {vecB1}
  mono _ _ _ := le_rfl
  finrank_eq i := by
    fin_cases i
    have hne : vecB1 ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    exact finrank_span_singleton hne
  isotropic _ u hu v hv := by
    rw [Submodule.mem_span_singleton] at hu hv
    rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [formB_apply]; simp [vecB1]
  maximal v hvv hvw := Or.inr ⟨0, by
    have hb : formB v vecB1 = 0 := hvw 0 vecB1 (Submodule.subset_span rfl)
    have h01 : v 0 = v 1 := sub_eq_zero.mp (by rw [formB_apply] at hb; simpa [vecB1] using hb)
    have h2 : v 2 = 0 := by
      rw [formB_apply] at hvv
      have hr := congrArg QI.re hvv
      simp only [h01, sub_self, zero_sub, QI.neg_re, QI.mul_re, conjQI_re,
        conjQI_im, mul_neg, sub_neg_eq_add, QI.zero_re] at hr
      exact QI.eq_zero_of_normSq (by linarith)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 0, ?_⟩
    ext j; fin_cases j <;> simp [vecB1, h01, h2]⟩

def leviBasisMat {R : Type*} [CommRing R] [Algebra ℚ R] (c d : QI) :
    Matrix (Fin 3) (Fin 3) (RI R) :=
  let cR := qiToRI R c
  let dR := qiToRI R d
  !![1, cR, 1 + dR;
     1, cR, dR - 1;
     0, 1,  2 * conjRI cR]

noncomputable def leviBasisInv {R : Type*} [CommRing R] [Algebra ℚ R] (c d : QI) :
    Matrix (Fin 3) (Fin 3) (RI R) :=
  let cR := qiToRI R c
  let dcR := conjRI (qiToRI R d)
  let half : RI R := qiToRI R (1 / 2 : ℚ)
  !![half * (1 + dcR), half * (1 - dcR), -cR;
     -conjRI cR,       conjRI cR,        1;
     half,             -half,            0]

lemma leviBasis_mul_inv {R : Type*} [CommRing R] [Algebra ℚ R] {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c)) :
    leviBasisMat (R := R) c d * leviBasisInv (R := R) c d = 1 ∧
    leviBasisInv (R := R) c d * leviBasisMat (R := R) c d = 1 := by
  have h2 : qiToRI R (2 : QI) = (2 : RI R) := RI.ext (map_ofNat (algebraMap ℚ R) 2) (map_zero _)
  have hhalf : qiToRI R (2 : QI)⁻¹ * (2 : RI R) = 1 := by
    rw [← h2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hrel' : qiToRI R d + qiToRI R (conjQI d) =
      (2 : RI R) * (qiToRI R c * qiToRI R (conjQI c)) := by
    have h := congrArg (qiToRI R) hcd
    rwa [map_add, map_mul, map_mul, h2] at h
  have hdc : qiToRI R (conjQI d) =
      (2 : RI R) * (qiToRI R c * qiToRI R (conjQI c)) - qiToRI R d :=
    eq_sub_of_add_eq' hrel'
  have hr1 : ∀ a : RI R, a * qiToRI R (2 : QI)⁻¹ * 2 = a := fun a => by
    rw [mul_assoc, hhalf, mul_one]
  have hr2 : ∀ a : RI R, qiToRI R (2 : QI)⁻¹ * a * 2 = a := fun a => by
    rw [mul_comm (qiToRI R (2 : QI)⁻¹) a, mul_assoc, hhalf, mul_one]
  have hr3 : ∀ a b : RI R, qiToRI R (2 : QI)⁻¹ * a * b * 2 = a * b := fun a b => by
    calc qiToRI R (2 : QI)⁻¹ * a * b * 2 = (qiToRI R (2 : QI)⁻¹ * 2) * (a * b) := by ring
      _ = a * b := by rw [hhalf, one_mul]
  have hr4 : ∀ a b : RI R, qiToRI R (2 : QI)⁻¹ * a * b * 4 = a * b * 2 := fun a b => by
    calc qiToRI R (2 : QI)⁻¹ * a * b * 4 = (qiToRI R (2 : QI)⁻¹ * 2) * (a * b * 2) := by ring
      _ = a * b * 2 := by rw [hhalf, one_mul]
  constructor <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [leviBasisMat, leviBasisInv, conjRI_qiToRI, hdc, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;>
    (try rw [one_div]) <;>
    (try simp only [hhalf, hr1, hr2, hr3, hr4]) <;>
    (try ring)

lemma leviBasis_gram {R : Type*} [CommRing R] [Algebra ℚ R] {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c)) :
    conjTrans (leviBasisMat (R := R) c d) * etaSign (fun j => (eps3 j : R)) *
      leviBasisMat (R := R) c d = !![0, 0, 2; 0, -1, 0; 2, 0, 0] := by
  have hrel : qiToRI R d + conjRI (qiToRI R d) =
      (2 : RI R) * (qiToRI R c * conjRI (qiToRI R c)) := by
    have h := congrArg (qiToRI R) hcd
    have h2 : qiToRI R (2 : QI) = (2 : RI R) := RI.ext (map_ofNat (algebraMap ℚ R) 2) (map_zero _)
    rw [map_add, map_mul, map_mul, ← conjRI_qiToRI, ← conjRI_qiToRI, h2] at h; exact h
  have heta : etaSign (fun j => (eps3 j : R)) = !![(1 : RI R), 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [etaSign, eps3] <;> exact RI.ext (by simp) (by simp)
  have hc2 : conjRI (2 : RI R) = 2 := RI.ext rfl neg_zero
  have hrel' : qiToRI R d + qiToRI R (conjQI d) =
      (2 : RI R) * (qiToRI R c * qiToRI R (conjQI c)) := by
    simpa only [conjRI_qiToRI] using hrel
  rw [heta]
  have hdc : qiToRI R (conjQI d) =
      (2 : RI R) * (qiToRI R c * qiToRI R (conjQI c)) - qiToRI R d :=
    eq_sub_of_add_eq' hrel'
  ext j k; fin_cases j <;> fin_cases k <;>
    simp [leviBasisMat, conjTrans, Matrix.mul_apply, Fin.sum_univ_three,
      map_add, map_sub, map_mul, conjRI_qiToRI, conjQI_conjQI, hdc, hc2] <;>
    ring

noncomputable def leviDiagMat {R : Type*} [CommRing R] [Algebra ℚ R] {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c)) (u : (RI R)ˣ) : MatU3 R := by
  let uc : (RI R)ˣ := Units.map conjRI.toMonoidHom u
  let D : Matrix (Fin 3) (Fin 3) (RI R) := Matrix.diagonal ![u.val, 1, uc.inv]
  let Dinv : Matrix (Fin 3) (Fin 3) (RI R) := Matrix.diagonal ![u.inv, 1, uc.val]
  let B := leviBasisMat (R := R) c d
  let Bi := leviBasisInv (R := R) c d
  have hBi := leviBasis_mul_inv (R := R) hcd
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext j k; fin_cases j <;> fin_cases k
    · exact u.val_inv
    · rfl
    · rfl
    · rfl
    · exact mul_one 1
    · rfl
    · rfl
    · rfl
    · exact uc.inv_val
  have hMN : (B * D * Bi) * (B * Dinv * Bi) = 1 := by
    calc B * D * Bi * (B * Dinv * Bi)
        = B * (D * (Bi * B) * Dinv) * Bi := by simp only [mul_assoc]
      _ = B * (D * Dinv) * Bi := by rw [hBi.2, mul_one]
      _ = B * Bi := by rw [hDD, mul_one]
      _ = 1 := hBi.1
  have hG : conjTrans D * !![(0 : RI R), 0, 2; 0, -1, 0; 2, 0, 0] * D =
      !![0, 0, 2; 0, -1, 0; 2, 0, 0] := by
    have h1 : conjRI u.val * uc.inv = 1 := uc.val_inv
    have h2 : conjRI uc.inv * u.val = 1 := by
      have h0 : conjRI (uc.inv * conjRI u.val) = conjRI 1 := congrArg conjRI uc.inv_val
      rw [map_mul, conjRI_conjRI, conjRI_one] at h0; exact h0
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination 2 * h1
    · linear_combination 2 * h2
  have hM : conjTrans (B * D * Bi) * etaSign (fun j => (eps3 j : R)) * (B * D * Bi) =
      etaSign (fun j => (eps3 j : R)) := by
    set E3 := etaSign (fun j => (eps3 j : R))
    calc conjTrans (B * D * Bi) * E3 * (B * D * Bi)
        = conjTrans Bi * (conjTrans D * (conjTrans B * E3 * B) * D) * Bi := by
          simp only [conjTrans_mul, mul_assoc]
      _ = conjTrans Bi * (conjTrans B * E3 * B) * Bi := by
          rw [leviBasis_gram hcd, hG]
      _ = conjTrans (B * Bi) * E3 * (B * Bi) := by
          simp only [conjTrans_mul, mul_assoc]
      _ = E3 := by rw [hBi.1, conjTrans_one, one_mul, mul_one]
  exact ⟨B * D * Bi, hM, matU_of_left_right eps3_sq hMN hM⟩

noncomputable def leviDiagHom {R : Type*} [CommRing R] [Algebra ℚ R] {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c)) : (RI R)ˣ →* MatU3 R where
  toFun := leviDiagMat hcd
  map_one' := Subtype.ext (by
    have h1 : Matrix.diagonal
        ![((1 : (RI R)ˣ)).val, (1 : RI R), (Units.map conjRI.toMonoidHom (1 : (RI R)ˣ)).inv] = 1 := by
      ext j k; fin_cases j <;> fin_cases k <;> simp
    change leviBasisMat c d * Matrix.diagonal
      ![((1 : (RI R)ˣ)).val, (1 : RI R), (Units.map conjRI.toMonoidHom (1 : (RI R)ˣ)).inv] *
      leviBasisInv c d = 1
    rw [h1, mul_one, (leviBasis_mul_inv hcd).1])
  map_mul' u v := Subtype.ext (by
    have hBi := (leviBasis_mul_inv (R := R) hcd).2
    change leviBasisMat c d * _ * leviBasisInv c d =
      (leviBasisMat c d * _ * leviBasisInv c d) * (leviBasisMat c d * _ * leviBasisInv c d)
    have hmid : ∀ X Y : Matrix (Fin 3) (Fin 3) (RI R),
        (leviBasisMat c d * X * leviBasisInv c d) * (leviBasisMat c d * Y * leviBasisInv c d) =
        leviBasisMat c d * (X * Y) * leviBasisInv c d := fun X Y => by
      calc leviBasisMat c d * X * leviBasisInv c d * (leviBasisMat c d * Y * leviBasisInv c d)
          = leviBasisMat c d * (X * (leviBasisInv c d * leviBasisMat c d) * Y) *
              leviBasisInv c d := by simp only [mul_assoc]
        _ = leviBasisMat c d * (X * Y) * leviBasisInv c d := by rw [hBi, mul_one]
    rw [hmid, Matrix.diagonal_mul_diagonal]
    congr 2; ext j k; fin_cases j <;> fin_cases k <;> simp [mul_comm])

lemma split_param (S : HyperbolicSplitting flagMain) :
    ∃ c d : QI, d + conjQI d = 2 * (c * conjQI c) ∧
      xBlock S Set.univ 0 = Submodule.span QI {vecB1} ∧
      yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI c]} ∧
      centralBlock S Set.univ = Submodule.span QI {![c, c, 1]} := by
  have hfin1 : ∀ a : Fin flagMain.rank, a = 0 := fun a => Fin.ext (Nat.lt_one_iff.mp a.2)
  have hsmul_r : ∀ (u v : V3) (a : QI), formB u (a • v) = conjQI a * formB u v := by
    intro u v a; simp only [formB_apply, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  have hsmul_l : ∀ (u v : V3) (a : QI), formB (a • u) v = a * formB u v := by
    intro u v a; simp only [formB_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc2 : conjQI (2 : QI) = 2 := QI.ext rfl neg_zero
  have h2half : (2 : QI) * (1 / 2 : QI) = 1 := mul_one_div_cancel two_ne_zero
  have hchalf : conjQI (1 / 2 : QI) = (1 / 2 : QI) := by
    apply mul_left_cancel₀ (two_ne_zero' QI)
    calc (2 : QI) * conjQI (1 / 2 : QI)
        = conjQI ((2 : QI) * (1 / 2 : QI)) := by rw [map_mul, hc2]
      _ = (2 : QI) * (1 / 2 : QI) := by rw [h2half, map_one]
  have hspan0 : Submodule.span QI {vecB1} = Submodule.span QI {S.x 0} := by
    have := S.span_eq 0
    have hset : S.x '' {j : Fin flagMain.rank | j ≤ 0} = {S.x 0} := by
      ext v; constructor
      · rintro ⟨j, _, rfl⟩; rw [hfin1 j]; rfl
      · rintro rfl; exact ⟨0, Set.mem_ofPred.mpr le_rfl, rfl⟩
    simpa [flagMain, hset] using this
  have hx_mem : S.x 0 ∈ Submodule.span QI {vecB1} := hspan0 ▸ Submodule.subset_span rfl
  rw [Submodule.mem_span_singleton] at hx_mem
  obtain ⟨lam, hlam⟩ := hx_mem
  have hxy0 : formB (S.x 0) (S.y 0) = 1 := by simpa using S.hxy 0 0
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [← hlam, h0, zero_smul, map_zero, LinearMap.zero_apply] at hxy0
    exact zero_ne_one hxy0
  let b3 : V3 := (2 * conjQI lam) • S.y 0
  have hb13 : formB vecB1 b3 = 2 := by
    have h1 : lam * formB vecB1 (S.y 0) = 1 := by
      rw [← hlam, hsmul_l] at hxy0; exact hxy0
    calc formB vecB1 ((2 * conjQI lam) • S.y 0)
        = conjQI (2 * conjQI lam) * formB vecB1 (S.y 0) := hsmul_r _ _ _
      _ = 2 * (lam * formB vecB1 (S.y 0)) := by rw [map_mul, conjQI_conjQI, hc2, mul_assoc]
      _ = 2 := by rw [h1, mul_one]
  have hb33 : formB b3 b3 = 0 := by
    dsimp only [b3]; rw [hsmul_l, hsmul_r, S.hy_iso 0 0, mul_zero, mul_zero]
  let c : QI := (1 / 2 : QI) * conjQI (b3 2)
  let d : QI := (1 / 2 : QI) * (b3 0 + b3 1)
  have hdiff : b3 0 - b3 1 = 2 := by
    have h := congrArg conjQI hb13
    rw [formB_apply, hc2] at h
    have hlhs : conjQI (vecB1 0 * conjQI (b3 0) - vecB1 1 * conjQI (b3 1) -
        vecB1 2 * conjQI (b3 2)) = b3 0 - b3 1 := by
      simp [vecB1, map_sub, conjQI_conjQI]
    rwa [hlhs] at h
  have hb3_eq : b3 = ![1 + d, d - 1, 2 * conjQI c] := by
    ext j; fin_cases j
    · change b3 0 = 1 + (1 / 2 : QI) * (b3 0 + b3 1)
      linear_combination (1 / 2 : QI) * hdiff + ((1 / 2 : QI) * (b3 0 - b3 1) - 1) * h2half
    · change b3 1 = (1 / 2 : QI) * (b3 0 + b3 1) - 1
      linear_combination -(1 / 2 : QI) * hdiff + (1 - (1 / 2 : QI) * (b3 0 - b3 1)) * h2half
    · change b3 2 = 2 * conjQI ((1 / 2 : QI) * conjQI (b3 2))
      rw [map_mul, conjQI_conjQI, hchalf, ← mul_assoc, h2half, one_mul]
  have hcd : d + conjQI d = 2 * (c * conjQI c) := by
    rw [hb3_eq, formB_apply] at hb33
    have hexp : (1 + d) * conjQI (1 + d) - (d - 1) * conjQI (d - 1) -
        (2 * conjQI c) * conjQI (2 * conjQI c) =
        2 * (d + conjQI d - 2 * (c * conjQI c)) := by
      simp only [map_add, map_sub, map_mul, map_one, conjQI_conjQI, hc2]; ring
    change (1 + d) * conjQI (1 + d) - (d - 1) * conjQI (d - 1) -
      (2 * conjQI c) * conjQI (2 * conjQI c) = 0 at hb33
    rw [hexp] at hb33
    exact sub_eq_zero.mp ((mul_eq_zero.mp hb33).resolve_left two_ne_zero)
  have hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1} := by
    have hset : S.x '' {a : Fin flagMain.rank |
        ∀ j ∈ (Set.univ : Set (Fin flagMain.rank)), a ≤ j ↔ (0 : Fin flagMain.rank) ≤ j} =
        {S.x 0} := by
      ext v; constructor
      · rintro ⟨a, _, rfl⟩; rw [hfin1 a]; rfl
      · rintro rfl; exact ⟨0, fun _ _ => Iff.rfl, rfl⟩
    rw [xBlock, hset, ← hspan0]
  have hyB : yBlock S Set.univ 0 = Submodule.span QI {b3} := by
    have hset : S.y '' {a : Fin flagMain.rank |
        ∀ j ∈ (Set.univ : Set (Fin flagMain.rank)), a ≤ j ↔ (0 : Fin flagMain.rank) ≤ j} =
        {S.y 0} := by
      ext v; constructor
      · rintro ⟨a, _, rfl⟩; rw [hfin1 a]; rfl
      · rintro rfl; exact ⟨0, fun _ _ => Iff.rfl, rfl⟩
    have hunit : (2 * conjQI lam : QI) ≠ 0 :=
      mul_ne_zero two_ne_zero fun h => hlam_ne (by simpa using congrArg conjQI h)
    rw [yBlock, hset]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨(2 * conjQI lam)⁻¹, inv_smul_smul₀ hunit (S.y 0)⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨2 * conjQI lam, rfl⟩
  have hcB : centralBlock S Set.univ = Submodule.span QI {![c, c, 1]} := by
    apply le_antisymm
    · intro v hv
      rw [centralBlock, mem_orthSubmodule_iff] at hv
      have hvb1 : formB v vecB1 = 0 := by
        have h1 : formB v (S.x 0) = 0 :=
          hv _ (Submodule.subset_span (Or.inl ⟨0, ⟨0, Set.mem_univ _, le_rfl⟩, rfl⟩))
        rw [← hlam, hsmul_r] at h1
        have hcl : conjQI lam ≠ 0 := fun h => hlam_ne (by simpa using congrArg conjQI h)
        exact (mul_eq_zero.mp h1).resolve_left hcl
      have hvb3 : formB v b3 = 0 := by
        have h1 : formB v (S.y 0) = 0 :=
          hv _ (Submodule.subset_span (Or.inr ⟨0, ⟨0, Set.mem_univ _, le_rfl⟩, rfl⟩))
        dsimp only [b3]; rw [hsmul_r, h1, mul_zero]
      have hv01 : v 0 = v 1 := sub_eq_zero.mp (by rw [formB_apply] at hvb1; simpa [vecB1] using hvb1)
      have hv0c : v 0 = v 2 * c := by
        rw [hb3_eq, formB_apply] at hvb3
        change v 0 * conjQI (1 + d) - v 1 * conjQI (d - 1) -
          v 2 * conjQI (2 * conjQI c) = 0 at hvb3
        rw [hv01] at hvb3
        have hexp : v 1 * conjQI (1 + d) - v 1 * conjQI (d - 1) -
            v 2 * conjQI (2 * conjQI c) = 2 * (v 1 - v 2 * c) := by
          simp only [map_add, map_sub, map_mul, map_one, conjQI_conjQI, hc2]; ring
        rw [hexp] at hvb3
        rw [hv01]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hvb3).resolve_left two_ne_zero)
      rw [Submodule.mem_span_singleton]
      refine ⟨v 2, ?_⟩
      ext j; fin_cases j <;> simp [hv0c, ← hv01]
    · rw [Submodule.span_singleton_le_iff_mem, centralBlock, mem_orthSubmodule_iff]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => formB ![c, c, 1] u = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
        · rw [hfin1 i, ← hlam, hsmul_r, formB_apply]; simp [vecB1]
        · rw [hfin1 i]
          have hunit : conjQI (2 * conjQI lam) ≠ 0 := by
            rw [map_mul, conjQI_conjQI, hc2]
            exact mul_ne_zero two_ne_zero hlam_ne
          apply mul_left_cancel₀ hunit
          rw [← hsmul_r, mul_zero]
          change formB ![c, c, 1] b3 = 0
          rw [hb3_eq, formB_apply]
          change c * conjQI (1 + d) - c * conjQI (d - 1) - 1 * conjQI (2 * conjQI c) = 0
          simp only [map_add, map_sub, map_mul, map_one, conjQI_conjQI, hc2]; ring
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [hsmul_r, hx, mul_zero]
  exact ⟨c, d, hcd, hxB, hb3_eq ▸ hyB, hcB⟩

lemma stabilizes_span_singleton_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : V3) (g : MatU3 R) :
    StabilizesSubspace (F := ℚ) formB R (Submodule.span QI {w}) ((u3Equiv R).symm g) ↔
      (∃ α : RI R, g.1.mulVec (fun j => qiToRI R (w j)) = fun j => α * qiToRI R (w j)) ∧
      (∃ β : RI R, (g⁻¹ : MatU3 R).1.mulVec (fun j => qiToRI R (w j)) =
        fun j => β * qiToRI R (w j)) := by
  let Φ := tensorVecEquiv (LinearEquiv.refl QI V3) R
  have hmem : ∀ x : R ⊗[ℚ] V3,
      x ∈ baseSubspace (F := ℚ) R (Submodule.span QI {w}) ↔
        ∃ α : RI R, Φ x = fun j => α * qiToRI R (w j) := by
    intro x; constructor
    · intro hx
      rw [baseSubspace, Submodule.baseChange_eq_span] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨u, hu, rfl⟩
        change u ∈ Submodule.span QI {w} at hu
        rw [Submodule.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        refine ⟨qiToRI R a, _root_.funext fun j => ?_⟩
        simp [Φ, map_mul]
      | zero => exact ⟨0, _root_.funext fun j => by simp⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        rcases h₁ with ⟨α₁, h₁⟩; rcases h₂ with ⟨α₂, h₂⟩
        exact ⟨α₁ + α₂, _root_.funext fun j => by
          simp [map_add, congr_fun h₁ j, congr_fun h₂ j, add_mul]⟩
      | smul r y _ hy =>
        rcases hy with ⟨α, hy⟩
        exact ⟨r • α, _root_.funext fun j => by
          simp [map_smul, congr_fun hy j, Algebra.smul_mul_assoc]⟩
    · rintro ⟨α, hα⟩
      have hiw : (⟨0, 1⟩ : QI) • w ∈ Submodule.span QI {w} :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hw : w ∈ Submodule.span QI {w} := Submodule.subset_span rfl
      have hxeq : x = α.re ⊗ₜ[ℚ] w + α.im ⊗ₜ[ℚ] ((⟨0, 1⟩ : QI) • w) := by
        apply Φ.injective; rw [hα]; ext j
        simp only [Φ, map_add, tensorVecEquiv_tmul, LinearEquiv.refl_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        apply RI.ext
        · simp [qiToRI]; ring
        · simp [qiToRI]
      rw [hxeq]
      exact Submodule.add_mem _ (Submodule.tmul_mem_baseChange_of_mem α.re hw)
        (Submodule.tmul_mem_baseChange_of_mem α.im hiw)
  have hhalf : ∀ m : MatU3 R,
      baseSubspace (F := ℚ) R (Submodule.span QI {w}) ≤
        (baseSubspace (F := ℚ) R (Submodule.span QI {w})).comap ((u3Equiv R).symm m).1.val ↔
      ∃ α : RI R, m.1.mulVec (fun j => qiToRI R (w j)) = fun j => α * qiToRI R (w j) := by
    intro m; constructor
    · intro h
      have hw : (1 : R) ⊗ₜ[ℚ] w ∈ baseSubspace (F := ℚ) R (Submodule.span QI {w}) :=
        Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span rfl)
      obtain ⟨α, hα⟩ := (hmem _).mp (h hw)
      refine ⟨α, ?_⟩
      dsimp only [u3Equiv] at hα
      rw [unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R,
        MulEquiv.apply_symm_apply] at hα
      have hΦ1 : Φ (1 ⊗ₜ[ℚ] w) = fun j => qiToRI R (w j) := _root_.funext fun j => by simp [Φ]
      rwa [hΦ1] at hα
    · rintro ⟨α, hα⟩ x hx
      obtain ⟨γ, hγ⟩ := (hmem x).mp hx
      refine (hmem _).mpr ⟨γ * α, ?_⟩
      dsimp only [u3Equiv]; rw [unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum R, MulEquiv.apply_symm_apply]
      change m.1.mulVec (Φ x) = _
      rw [hγ]
      have : m.1.mulVec (fun j => γ * qiToRI R (w j)) =
          fun j => γ * m.1.mulVec (fun k => qiToRI R (w k)) j := by
        ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [this, hα]; ext j; ring
  have hinv_eq : ((u3Equiv R).symm g).1.inv = ((u3Equiv R).symm g⁻¹).1.val := by
    rw [map_inv]; rfl
  simp only [StabilizesSubspace, hinv_eq, hhalf]

lemma stdLevi_mem_iff_diag {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : HyperbolicSplitting flagMain} {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c))
    (hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1})
    (hyB : yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI c]})
    (hcB : centralBlock S Set.univ = Submodule.span QI {![c, c, 1]})
    (g : MatU3 R) :
    (u3Equiv R).symm g ∈ stdLevi (F := ℚ) S Set.univ R ↔
      ∃ α β γ : RI R,
        g.1 = leviBasisMat c d * Matrix.diagonal ![α, β, γ] * leviBasisInv c d ∧
        ∃ α' β' γ' : RI R,
          (g⁻¹ : MatU3 R).1 =
            leviBasisMat c d * Matrix.diagonal ![α', β', γ'] * leviBasisInv c d := by
  let B := leviBasisMat (R := R) c d
  let Bi := leviBasisInv (R := R) c d
  have hBi := leviBasis_mul_inv (R := R) hcd
  let w0 : V3 := vecB1
  let w1 : V3 := ![c, c, 1]
  let w2 : V3 := ![1 + d, d - 1, 2 * conjQI c]
  have hcol0 : (fun j => qiToRI R (w0 j)) = fun j => B j 0 := by
    ext j; fin_cases j <;> simp [w0, vecB1, B, leviBasisMat, map_one, map_zero]
  have hcol1 : (fun j => qiToRI R (w1 j)) = fun j => B j 1 := by
    ext j; fin_cases j <;> simp [w1, B, leviBasisMat, map_one]
  have h2R : qiToRI R (2 : QI) = (2 : RI R) := RI.ext (map_ofNat (algebraMap ℚ R) 2) (map_zero _)
  have hcol2 : (fun j => qiToRI R (w2 j)) = fun j => B j 2 := by
    ext j; fin_cases j <;>
      simp [w2, B, leviBasisMat, map_add, map_sub, map_mul, map_one, conjRI_qiToRI, h2R]
  have hmat_iff : ∀ M : Matrix (Fin 3) (Fin 3) (RI R),
      ((∃ α, M.mulVec (fun j => B j 0) = fun j => α * B j 0) ∧
       (∃ β, M.mulVec (fun j => B j 1) = fun j => β * B j 1) ∧
       (∃ γ, M.mulVec (fun j => B j 2) = fun j => γ * B j 2)) ↔
      ∃ α β γ : RI R, M = B * Matrix.diagonal ![α, β, γ] * Bi := by
    intro M; constructor
    · rintro ⟨⟨α, h0⟩, ⟨β, h1⟩, ⟨γ, h2⟩⟩
      refine ⟨α, β, γ, ?_⟩
      have hMB : M * B = B * Matrix.diagonal ![α, β, γ] := by
        ext j k; rw [Matrix.mul_diagonal]
        fin_cases k
        · exact (congr_fun h0 j).trans (mul_comm _ _)
        · exact (congr_fun h1 j).trans (mul_comm _ _)
        · exact (congr_fun h2 j).trans (mul_comm _ _)
      calc M = M * (B * Bi) := by rw [hBi.1, mul_one]
        _ = (M * B) * Bi := by rw [mul_assoc]
        _ = B * Matrix.diagonal ![α, β, γ] * Bi := by rw [hMB]
    · rintro ⟨α, β, γ, rfl⟩
      have hMB : (B * Matrix.diagonal ![α, β, γ] * Bi) * B = B * Matrix.diagonal ![α, β, γ] := by
        rw [mul_assoc, hBi.2, mul_one]
      refine ⟨⟨α, _root_.funext fun j => ?_⟩, ⟨β, _root_.funext fun j => ?_⟩,
        ⟨γ, _root_.funext fun j => ?_⟩⟩
      · have h := congr_fun (congr_fun hMB j) 0
        rw [Matrix.mul_diagonal] at h; exact h.trans (mul_comm _ _)
      · have h := congr_fun (congr_fun hMB j) 1
        rw [Matrix.mul_diagonal] at h; exact h.trans (mul_comm _ _)
      · have h := congr_fun (congr_fun hMB j) 2
        rw [Matrix.mul_diagonal] at h; exact h.trans (mul_comm _ _)
  have hlev_iff : (u3Equiv R).symm g ∈ stdLevi (F := ℚ) S Set.univ R ↔
      StabilizesSubspace (F := ℚ) formB R (Submodule.span QI {w0}) ((u3Equiv R).symm g) ∧
      StabilizesSubspace (F := ℚ) formB R (Submodule.span QI {w2}) ((u3Equiv R).symm g) ∧
      StabilizesSubspace (F := ℚ) formB R (Submodule.span QI {w1}) ((u3Equiv R).symm g) := by
    change (∀ k : Fin 1, k ∈ (Set.univ : Set (Fin 1)) → _) ∧ _ ↔ _
    rw [Fin.forall_fin_one, ← hxB, ← hyB, ← hcB]
    exact ⟨fun h => ⟨(h.1 (Set.mem_univ _)).1, (h.1 (Set.mem_univ _)).2, h.2⟩,
      fun h => ⟨fun _ => ⟨h.1, h.2.1⟩, h.2.2⟩⟩
  rw [hlev_iff, stabilizes_span_singleton_iff, stabilizes_span_singleton_iff,
    stabilizes_span_singleton_iff]
  simp only [congr_fun hcol0, congr_fun hcol1, congr_fun hcol2]
  have hreorder : ∀ (P0 Q0 P1 Q1 P2 Q2 : Prop),
      ((P0 ∧ Q0) ∧ (P2 ∧ Q2) ∧ (P1 ∧ Q1)) ↔ ((P0 ∧ P1 ∧ P2) ∧ (Q0 ∧ Q1 ∧ Q2)) := by tauto
  rw [hreorder, hmat_iff g.1, hmat_iff (g⁻¹ : MatU3 R).1]
  exact ⟨fun ⟨⟨α, β, γ, h⟩, h'⟩ => ⟨α, β, γ, h, h'⟩,
    fun ⟨α, β, γ, h, h'⟩ => ⟨⟨α, β, γ, h⟩, h'⟩⟩

lemma stdLevi_comm {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : HyperbolicSplitting flagMain)
    (m₁ m₂ : stdLevi (F := ℚ) S Set.univ R) : m₁ * m₂ = m₂ * m₁ := by
  obtain ⟨c, d, hcd, hxB, hyB, hcB⟩ := split_param S
  have h1 : (u3Equiv R).symm (u3Equiv R m₁.1) ∈ stdLevi (F := ℚ) S Set.univ R := by
    rw [MulEquiv.symm_apply_apply]; exact m₁.2
  have h2 : (u3Equiv R).symm (u3Equiv R m₂.1) ∈ stdLevi (F := ℚ) S Set.univ R := by
    rw [MulEquiv.symm_apply_apply]; exact m₂.2
  obtain ⟨α₁, β₁, γ₁, hg₁, -⟩ := (stdLevi_mem_iff_diag hcd hxB hyB hcB _).mp h1
  obtain ⟨α₂, β₂, γ₂, hg₂, -⟩ := (stdLevi_mem_iff_diag hcd hxB hyB hcB _).mp h2
  have hBi := (leviBasis_mul_inv (R := R) hcd).2
  apply Subtype.ext; apply (u3Equiv R).injective; apply Subtype.ext
  simp only [Subgroup.coe_mul, map_mul, MatU3.mul_val, hg₁, hg₂]
  have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) (RI R),
      (leviBasisMat c d * X * leviBasisInv c d) * (leviBasisMat c d * Y * leviBasisInv c d) =
      leviBasisMat c d * (X * Y) * leviBasisInv c d := fun X Y => by
    calc leviBasisMat c d * X * leviBasisInv c d * (leviBasisMat c d * Y * leviBasisInv c d)
        = leviBasisMat c d * (X * (leviBasisInv c d * leviBasisMat c d) * Y) *
            leviBasisInv c d := by simp only [mul_assoc]
      _ = leviBasisMat c d * (X * Y) * leviBasisInv c d := by rw [hBi, mul_one]
  rw [hmul, hmul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; ext j k; fin_cases j <;> fin_cases k <;> simp [mul_comm]

lemma leviDiag_mem_stdLevi {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : HyperbolicSplitting flagMain} {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c))
    (hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1})
    (hyB : yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI c]})
    (hcB : centralBlock S Set.univ = Submodule.span QI {![c, c, 1]})
    (u : (RI R)ˣ) :
    (u3Equiv R).symm (leviDiagHom hcd u) ∈ stdLevi (F := ℚ) S Set.univ R := by
  rw [stdLevi_mem_iff_diag hcd hxB hyB hcB]
  refine ⟨u.val, 1, (Units.map conjRI.toMonoidHom u).inv, rfl, ?_⟩
  rw [← map_inv (leviDiagHom hcd)]
  exact ⟨(u⁻¹).val, 1, (Units.map conjRI.toMonoidHom u⁻¹).inv, rfl⟩

lemma insertInf_mem_stdLevi {S : HyperbolicSplitting flagMain} {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c))
    (hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1})
    (hyB : yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI c]})
    (hcB : centralBlock S Set.univ = Submodule.span QI {![c, c, 1]})
    (v0 : InfinitePlace ℚ) (u : (RI v0.Completion)ˣ) :
    (u3Equiv AdeleQ).symm (insertInfMat eps3_sq v0 (leviDiagHom hcd u)) ∈
      stdLevi (F := ℚ) S Set.univ AdeleQ := by
  let uA : (RI AdeleQ)ˣ :=
    { val := ⟨insertInfRing v0 u.val.re 1, insertInfRing v0 u.val.im 0⟩
      inv := ⟨insertInfRing v0 u.inv.re 1, insertInfRing v0 u.inv.im 0⟩
      val_inv := by
        have hre := congrArg RI.re u.val_inv
        have him := congrArg RI.im u.val_inv
        simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] at hre him
        apply RI.ext <;> simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] <;> apply Prod.ext
        · apply _root_.funext; intro v
          change (insertInfRing v0 u.val.re 1).1 v * (insertInfRing v0 u.inv.re 1).1 v -
            (insertInfRing v0 u.val.im 0).1 v * (insertInfRing v0 u.inv.im 0).1 v = 1
          by_cases hv : v = v0
          · subst hv; simpa only [insertInfRing_fst_same] using hre
          · simp [insertInfRing_fst_ne v0 v hv]
        · apply DFunLike.ext; intro v
          change (insertInfRing v0 u.val.re 1).2 v * (insertInfRing v0 u.inv.re 1).2 v -
            (insertInfRing v0 u.val.im 0).2 v * (insertInfRing v0 u.inv.im 0).2 v = 1
          simp
        · apply _root_.funext; intro v
          change (insertInfRing v0 u.val.re 1).1 v * (insertInfRing v0 u.inv.im 0).1 v +
            (insertInfRing v0 u.val.im 0).1 v * (insertInfRing v0 u.inv.re 1).1 v = 0
          by_cases hv : v = v0
          · subst hv; simpa only [insertInfRing_fst_same] using him
          · simp [insertInfRing_fst_ne v0 v hv]
        · apply DFunLike.ext; intro v
          change (insertInfRing v0 u.val.re 1).2 v * (insertInfRing v0 u.inv.im 0).2 v +
            (insertInfRing v0 u.val.im 0).2 v * (insertInfRing v0 u.inv.re 1).2 v = 0
          simp
      inv_val := by
        have hre := congrArg RI.re u.inv_val
        have him := congrArg RI.im u.inv_val
        simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] at hre him
        apply RI.ext <;> simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] <;> apply Prod.ext
        · apply _root_.funext; intro v
          change (insertInfRing v0 u.inv.re 1).1 v * (insertInfRing v0 u.val.re 1).1 v -
            (insertInfRing v0 u.inv.im 0).1 v * (insertInfRing v0 u.val.im 0).1 v = 1
          by_cases hv : v = v0
          · subst hv; simpa only [insertInfRing_fst_same] using hre
          · simp [insertInfRing_fst_ne v0 v hv]
        · apply DFunLike.ext; intro v
          change (insertInfRing v0 u.inv.re 1).2 v * (insertInfRing v0 u.val.re 1).2 v -
            (insertInfRing v0 u.inv.im 0).2 v * (insertInfRing v0 u.val.im 0).2 v = 1
          simp
        · apply _root_.funext; intro v
          change (insertInfRing v0 u.inv.re 1).1 v * (insertInfRing v0 u.val.im 0).1 v +
            (insertInfRing v0 u.inv.im 0).1 v * (insertInfRing v0 u.val.re 1).1 v = 0
          by_cases hv : v = v0
          · subst hv; simpa only [insertInfRing_fst_same] using him
          · simp [insertInfRing_fst_ne v0 v hv]
        · apply DFunLike.ext; intro v
          change (insertInfRing v0 u.inv.re 1).2 v * (insertInfRing v0 u.val.im 0).2 v +
            (insertInfRing v0 u.inv.im 0).2 v * (insertInfRing v0 u.val.re 1).2 v = 0
          simp }
  have heq : insertInfMat eps3_sq v0 (leviDiagHom hcd u) = leviDiagHom hcd uA := by
    have hmap_diag : ∀ {T : Type} [CommRing T] [Algebra ℚ T] (φ : AdeleQ →ₐ[ℚ] T),
        MatU.mapHom eps3_sq φ.toRingHom (leviDiagHom hcd uA) =
          leviDiagHom hcd (Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA) := by
      intro T _ _ φ; apply Subtype.ext
      let D : Matrix (Fin 3) (Fin 3) (RI AdeleQ) :=
        Matrix.diagonal ![uA.val, 1, (Units.map conjRI.toMonoidHom uA).inv]
      let DT : Matrix (Fin 3) (Fin 3) (RI T) :=
        Matrix.diagonal
          ![(Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA).val, 1,
            (Units.map conjRI.toMonoidHom
              (Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA)).inv]
      change (leviBasisMat c d * D * leviBasisInv c d).map (RI.mapRingHom φ.toRingHom) =
        leviBasisMat c d * DT * leviBasisInv c d
      have hmap_mul : ∀ (X Y : Matrix (Fin 3) (Fin 3) _),
          (X * Y).map (RI.mapRingHom φ.toRingHom) =
            X.map (RI.mapRingHom φ.toRingHom) * Y.map (RI.mapRingHom φ.toRingHom) :=
        fun X Y => by
          simpa only [RingHom.mapMatrix_apply] using
            (RI.mapRingHom φ.toRingHom).mapMatrix.map_mul X Y
      rw [hmap_mul, hmap_mul]
      have hqφ : ∀ z : QI, RI.mapRingHom (φ : AdeleQ →+* T) (qiToRI AdeleQ z) = qiToRI T z :=
        RI.mapRingHom_qiToRI φ
      have hB : (leviBasisMat (R := AdeleQ) c d).map (RI.mapRingHom φ.toRingHom) =
          leviBasisMat (R := T) c d := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisMat, map_add, map_sub, map_mul, map_one, map_zero, map_ofNat,
            conjRI_qiToRI, hqφ]
      have hD : D.map (RI.mapRingHom φ.toRingHom) = DT := by
        ext j k; rw [Matrix.map_apply]; fin_cases j <;> fin_cases k
        · rfl
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_one (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact RI.ext rfl (map_neg φ uA.inv.im)
      have hBi : (leviBasisInv (R := AdeleQ) c d).map (RI.mapRingHom φ.toRingHom) =
          leviBasisInv (R := T) c d := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisInv, map_add, map_sub, map_mul, map_one, map_zero, conjRI_qiToRI, hqφ]
      rw [hB, hD, hBi]
    apply Subtype.ext; ext j k; apply RI.ext <;> apply Prod.ext
    · apply _root_.funext; intro v; by_cases hv : v = v0
      · subst hv
        have h1 := mapHom_insertInfMat_same eps3_sq v (leviDiagHom hcd u)
        have h2 := hmap_diag (infPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = u := by
          apply Units.ext; exact RI.ext (insertInfRing_fst_same v u.val.re 1) (insertInfRing_fst_same v u.val.im 0)
        rw [huA] at h2
        exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).re) (h1.trans h2.symm)
      · have h1 := mapHom_insertInfMat_ne eps3_sq v0 v hv (leviDiagHom hcd u)
        have h2 := hmap_diag (infPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
          apply Units.ext; exact RI.ext ((insertInfRing_fst_ne v0 v hv u.val.re 1).trans (map_one _)) ((insertInfRing_fst_ne v0 v hv u.val.im 0).trans (map_zero _))
        rw [huA, map_one] at h2
        exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).re) (h1.trans h2.symm)
    · apply DFunLike.ext; intro v
      have h1 := mapHom_insertInfMat_fin eps3_sq v0 v (leviDiagHom hcd u)
      have h2 := hmap_diag (finPlaceAlgHom v)
      have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
        apply Units.ext; exact RI.ext ((insertInfRing_snd v0 v u.val.re 1).trans (map_one _)) ((insertInfRing_snd v0 v u.val.im 0).trans (map_zero _))
      rw [huA, map_one] at h2
      exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).re) (h1.trans h2.symm)
    · apply _root_.funext; intro v; by_cases hv : v = v0
      · subst hv
        have h1 := mapHom_insertInfMat_same eps3_sq v (leviDiagHom hcd u)
        have h2 := hmap_diag (infPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = u := by
          apply Units.ext; exact RI.ext (insertInfRing_fst_same v u.val.re 1) (insertInfRing_fst_same v u.val.im 0)
        rw [huA] at h2
        exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).im) (h1.trans h2.symm)
      · have h1 := mapHom_insertInfMat_ne eps3_sq v0 v hv (leviDiagHom hcd u)
        have h2 := hmap_diag (infPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
          apply Units.ext; exact RI.ext ((insertInfRing_fst_ne v0 v hv u.val.re 1).trans (map_one _)) ((insertInfRing_fst_ne v0 v hv u.val.im 0).trans (map_zero _))
        rw [huA, map_one] at h2
        exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).im) (h1.trans h2.symm)
    · apply DFunLike.ext; intro v
      have h1 := mapHom_insertInfMat_fin eps3_sq v0 v (leviDiagHom hcd u)
      have h2 := hmap_diag (finPlaceAlgHom v)
      have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
        apply Units.ext; exact RI.ext ((insertInfRing_snd v0 v u.val.re 1).trans (map_one _)) ((insertInfRing_snd v0 v u.val.im 0).trans (map_zero _))
      rw [huA, map_one] at h2
      exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).im) (h1.trans h2.symm)
  rw [heq]
  exact leviDiag_mem_stdLevi hcd hxB hyB hcB uA

lemma insertFin_mem_stdLevi {S : HyperbolicSplitting flagMain} {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c))
    (hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1})
    (hyB : yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI c]})
    (hcB : centralBlock S Set.univ = Submodule.span QI {![c, c, 1]})
    (v0 : HeightOneSpectrum (𝓞 ℚ)) (u : (RI (v0.adicCompletion ℚ))ˣ) :
    (u3Equiv AdeleQ).symm (insertFinMat eps3_sq v0 (leviDiagHom hcd u)) ∈
      stdLevi (F := ℚ) S Set.univ AdeleQ := by
  let uA : (RI AdeleQ)ˣ :=
    { val := ⟨insertFinRing v0 u.val.re 1, insertFinRing v0 u.val.im 0⟩
      inv := ⟨insertFinRing v0 u.inv.re 1, insertFinRing v0 u.inv.im 0⟩
      val_inv := by
        have hre := congrArg RI.re u.val_inv
        have him := congrArg RI.im u.val_inv
        simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] at hre him
        apply RI.ext <;> simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] <;> apply Prod.ext
        · apply _root_.funext; intro v
          change (insertFinRing v0 u.val.re 1).1 v * (insertFinRing v0 u.inv.re 1).1 v -
            (insertFinRing v0 u.val.im 0).1 v * (insertFinRing v0 u.inv.im 0).1 v = 1
          simp
        · apply DFunLike.ext; intro v
          change (insertFinRing v0 u.val.re 1).2 v * (insertFinRing v0 u.inv.re 1).2 v -
            (insertFinRing v0 u.val.im 0).2 v * (insertFinRing v0 u.inv.im 0).2 v = 1
          by_cases hv : v = v0
          · subst hv; simpa only [insertFinRing_snd_same] using hre
          · simp [insertFinRing_snd_ne v0 v hv]
        · apply _root_.funext; intro v
          change (insertFinRing v0 u.val.re 1).1 v * (insertFinRing v0 u.inv.im 0).1 v +
            (insertFinRing v0 u.val.im 0).1 v * (insertFinRing v0 u.inv.re 1).1 v = 0
          simp
        · apply DFunLike.ext; intro v
          change (insertFinRing v0 u.val.re 1).2 v * (insertFinRing v0 u.inv.im 0).2 v +
            (insertFinRing v0 u.val.im 0).2 v * (insertFinRing v0 u.inv.re 1).2 v = 0
          by_cases hv : v = v0
          · subst hv; simpa only [insertFinRing_snd_same] using him
          · simp [insertFinRing_snd_ne v0 v hv]
      inv_val := by
        have hre := congrArg RI.re u.inv_val
        have him := congrArg RI.im u.inv_val
        simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] at hre him
        apply RI.ext <;> simp only [RI.mul_re, RI.mul_im, RI.one_re, RI.one_im] <;> apply Prod.ext
        · apply _root_.funext; intro v
          change (insertFinRing v0 u.inv.re 1).1 v * (insertFinRing v0 u.val.re 1).1 v -
            (insertFinRing v0 u.inv.im 0).1 v * (insertFinRing v0 u.val.im 0).1 v = 1
          simp
        · apply DFunLike.ext; intro v
          change (insertFinRing v0 u.inv.re 1).2 v * (insertFinRing v0 u.val.re 1).2 v -
            (insertFinRing v0 u.inv.im 0).2 v * (insertFinRing v0 u.val.im 0).2 v = 1
          by_cases hv : v = v0
          · subst hv; simpa only [insertFinRing_snd_same] using hre
          · simp [insertFinRing_snd_ne v0 v hv]
        · apply _root_.funext; intro v
          change (insertFinRing v0 u.inv.re 1).1 v * (insertFinRing v0 u.val.im 0).1 v +
            (insertFinRing v0 u.inv.im 0).1 v * (insertFinRing v0 u.val.re 1).1 v = 0
          simp
        · apply DFunLike.ext; intro v
          change (insertFinRing v0 u.inv.re 1).2 v * (insertFinRing v0 u.val.im 0).2 v +
            (insertFinRing v0 u.inv.im 0).2 v * (insertFinRing v0 u.val.re 1).2 v = 0
          by_cases hv : v = v0
          · subst hv; simpa only [insertFinRing_snd_same] using him
          · simp [insertFinRing_snd_ne v0 v hv] }
  have heq : insertFinMat eps3_sq v0 (leviDiagHom hcd u) = leviDiagHom hcd uA := by
    have hmap_diag : ∀ {T : Type} [CommRing T] [Algebra ℚ T] (φ : AdeleQ →ₐ[ℚ] T),
        MatU.mapHom eps3_sq φ.toRingHom (leviDiagHom hcd uA) =
          leviDiagHom hcd (Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA) := by
      intro T _ _ φ; apply Subtype.ext
      let D : Matrix (Fin 3) (Fin 3) (RI AdeleQ) :=
        Matrix.diagonal ![uA.val, 1, (Units.map conjRI.toMonoidHom uA).inv]
      let DT : Matrix (Fin 3) (Fin 3) (RI T) :=
        Matrix.diagonal
          ![(Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA).val, 1,
            (Units.map conjRI.toMonoidHom
              (Units.map (RI.mapRingHom φ.toRingHom).toMonoidHom uA)).inv]
      change (leviBasisMat c d * D * leviBasisInv c d).map (RI.mapRingHom φ.toRingHom) =
        leviBasisMat c d * DT * leviBasisInv c d
      have hmap_mul : ∀ (X Y : Matrix (Fin 3) (Fin 3) _),
          (X * Y).map (RI.mapRingHom φ.toRingHom) =
            X.map (RI.mapRingHom φ.toRingHom) * Y.map (RI.mapRingHom φ.toRingHom) :=
        fun X Y => by
          simpa only [RingHom.mapMatrix_apply] using
            (RI.mapRingHom φ.toRingHom).mapMatrix.map_mul X Y
      rw [hmap_mul, hmap_mul]
      have hqφ : ∀ z : QI, RI.mapRingHom (φ : AdeleQ →+* T) (qiToRI AdeleQ z) = qiToRI T z :=
        RI.mapRingHom_qiToRI φ
      have hB : (leviBasisMat (R := AdeleQ) c d).map (RI.mapRingHom φ.toRingHom) =
          leviBasisMat (R := T) c d := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisMat, map_add, map_sub, map_mul, map_one, map_zero, map_ofNat,
            conjRI_qiToRI, hqφ]
      have hD : D.map (RI.mapRingHom φ.toRingHom) = DT := by
        ext j k; rw [Matrix.map_apply]; fin_cases j <;> fin_cases k
        · rfl
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_one (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact map_zero (RI.mapRingHom φ.toRingHom)
        · exact RI.ext rfl (map_neg φ uA.inv.im)
      have hBi : (leviBasisInv (R := AdeleQ) c d).map (RI.mapRingHom φ.toRingHom) =
          leviBasisInv (R := T) c d := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisInv, map_add, map_sub, map_mul, map_one, map_zero, conjRI_qiToRI, hqφ]
      rw [hB, hD, hBi]
    apply Subtype.ext; ext j k; apply RI.ext <;> apply Prod.ext
    · apply _root_.funext; intro v
      have h1 := mapHom_insertFinMat_inf eps3_sq v0 v (leviDiagHom hcd u)
      have h2 := hmap_diag (infPlaceAlgHom v)
      have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
        apply Units.ext; exact RI.ext ((insertFinRing_fst v0 v u.val.re 1).trans (map_one _)) ((insertFinRing_fst v0 v u.val.im 0).trans (map_zero _))
      rw [huA, map_one] at h2
      exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).re) (h1.trans h2.symm)
    · apply DFunLike.ext; intro v; by_cases hv : v = v0
      · subst hv
        have h1 := mapHom_insertFinMat_same eps3_sq v (leviDiagHom hcd u)
        have h2 := hmap_diag (finPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = u := by
          apply Units.ext; exact RI.ext (insertFinRing_snd_same v u.val.re 1) (insertFinRing_snd_same v u.val.im 0)
        rw [huA] at h2
        exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).re) (h1.trans h2.symm)
      · have h1 := mapHom_insertFinMat_ne eps3_sq v0 v hv (leviDiagHom hcd u)
        have h2 := hmap_diag (finPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
          apply Units.ext; exact RI.ext ((insertFinRing_snd_ne v0 v hv u.val.re 1).trans (map_one _)) ((insertFinRing_snd_ne v0 v hv u.val.im 0).trans (map_zero _))
        rw [huA, map_one] at h2
        exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).re) (h1.trans h2.symm)
    · apply _root_.funext; intro v
      have h1 := mapHom_insertFinMat_inf eps3_sq v0 v (leviDiagHom hcd u)
      have h2 := hmap_diag (infPlaceAlgHom v)
      have huA : Units.map (RI.mapRingHom (infPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
        apply Units.ext; exact RI.ext ((insertFinRing_fst v0 v u.val.re 1).trans (map_one _)) ((insertFinRing_fst v0 v u.val.im 0).trans (map_zero _))
      rw [huA, map_one] at h2
      exact congrArg (fun g : MatU3 v.Completion => (g.1 j k).im) (h1.trans h2.symm)
    · apply DFunLike.ext; intro v; by_cases hv : v = v0
      · subst hv
        have h1 := mapHom_insertFinMat_same eps3_sq v (leviDiagHom hcd u)
        have h2 := hmap_diag (finPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = u := by
          apply Units.ext; exact RI.ext (insertFinRing_snd_same v u.val.re 1) (insertFinRing_snd_same v u.val.im 0)
        rw [huA] at h2
        exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).im) (h1.trans h2.symm)
      · have h1 := mapHom_insertFinMat_ne eps3_sq v0 v hv (leviDiagHom hcd u)
        have h2 := hmap_diag (finPlaceAlgHom v)
        have huA : Units.map (RI.mapRingHom (finPlaceAlgHom v).toRingHom).toMonoidHom uA = 1 := by
          apply Units.ext; exact RI.ext ((insertFinRing_snd_ne v0 v hv u.val.re 1).trans (map_one _)) ((insertFinRing_snd_ne v0 v hv u.val.im 0).trans (map_zero _))
        rw [huA, map_one] at h2
        exact congrArg (fun g : MatU3 (v.adicCompletion ℚ) => (g.1 j k).im) (h1.trans h2.symm)
  rw [heq]
  exact leviDiag_mem_stdLevi hcd hxB hyB hcB uA

lemma abelian_levi_absorb {S : HyperbolicSplitting flagMain}
    {K : Subgroup (UnitaryPoints (F := ℚ) formB AdeleQ)}
    (hgood : IsGoodMaximalCompact (F := ℚ) formB S K)
    (H : Subgroup (stdLevi (F := ℚ) S Set.univ AdeleQ))
    (hHc : @IsCompact _
      (@TopologicalSpace.induced _ _ Subtype.val (unitaryTopology (F := ℚ) formB AdeleQ))
      (H : Set (stdLevi (F := ℚ) S Set.univ AdeleQ))) :
    ∀ m ∈ H, m.1 ∈ K := by
  let M0 := stdLevi (F := ℚ) S Set.univ AdeleQ
  let τU : TopologicalSpace (UnitaryPoints (F := ℚ) formB AdeleQ) :=
    unitaryTopology (F := ℚ) formB AdeleQ
  let τM : TopologicalSpace M0 := @TopologicalSpace.induced _ _ Subtype.val τU
  let KM : Subgroup M0 := K.subgroupOf M0
  have hKM := hgood.2.2.2.2 Set.univ
  let L : Subgroup M0 := KM ⊔ H
  have hL_set : (L : Set M0) = Set.image2 (· * ·) (KM : Set M0) (H : Set M0) := by
    ext x; constructor
    · intro hx
      change x ∈ KM ⊔ H at hx
      rw [Subgroup.sup_eq_closure] at hx
      refine Subgroup.closure_induction
        (p := fun x _ => x ∈ Set.image2 (· * ·) (KM : Set M0) (H : Set M0))
        ?_ ⟨1, KM.one_mem, 1, H.one_mem, mul_one 1⟩ ?_ ?_ hx
      · rintro z (ha | hb)
        · exact ⟨z, ha, 1, H.one_mem, mul_one z⟩
        · exact ⟨1, KM.one_mem, z, hb, one_mul z⟩
      · rintro _ _ _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, KM.mul_mem ha₁ ha₂, b₁ * b₂, H.mul_mem hb₁ hb₂, ?_⟩
        change (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂)
        calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp [mul_assoc]
          _ = a₁ * (b₁ * a₂) * b₂ := by rw [stdLevi_comm S a₂ b₁]
          _ = (a₁ * b₁) * (a₂ * b₂) := by simp [mul_assoc]
      · rintro _ _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, KM.inv_mem ha, b⁻¹, H.inv_mem hb, ?_⟩
        change a⁻¹ * b⁻¹ = (a * b)⁻¹
        rw [mul_inv_rev, stdLevi_comm S b⁻¹ a⁻¹]
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact L.mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  have hmul_cont : @Continuous (M0 × M0) M0 (@instTopologicalSpaceProd _ _ τM τM) τM
      (fun p => p.1 * p.2) := by
    let e3 := u3Homeo AdeleQ
    have hmulU : @Continuous _ _ (@instTopologicalSpaceProd _ _ τU τU) τU
        (fun p : UnitaryPoints (F := ℚ) formB AdeleQ × _ => p.1 * p.2) := by
      have : (fun p : UnitaryPoints (F := ℚ) formB AdeleQ × _ => p.1 * p.2) =
          fun p => e3.symm (e3 p.1 * e3 p.2) := _root_.funext fun p => by
        change p.1 * p.2 = e3.symm (u3Equiv AdeleQ p.1 * u3Equiv AdeleQ p.2)
        rw [← map_mul]; exact (e3.symm_apply_apply (p.1 * p.2)).symm
      rw [this]
      exact e3.symm.continuous.comp
        ((e3.continuous.comp continuous_fst).mul (e3.continuous.comp continuous_snd))
    let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB AdeleQ) := τU
    let _ : TopologicalSpace M0 := τM
    rw [continuous_induced_rng]
    exact hmulU.comp (Continuous.prodMap continuous_subtype_val continuous_subtype_val)
  have hLc : @IsCompact M0 τM (L : Set M0) := by
    let _ : TopologicalSpace M0 := τM
    rw [hL_set, ← Set.image_prod]
    exact (hKM.1.prod hHc).image hmul_cont
  have heq : L = KM := hKM.2 L hLc le_sup_left
  intro m hm
  have : m ∈ KM := heq ▸ Subgroup.mem_sup_right hm
  exact this

/-! ### Section 6. Step 1 (archimedean `c = 0`) and Step 2 (`p = 5` contradiction) -/

def matU2NegOne (R : Type*) [CommRing R] : MatU2 R :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) (RI R)),
   by
     have hct : conjTrans (-(1 : Matrix (Fin 2) (Fin 2) (RI R))) = -1 := by
       ext j k; fin_cases j <;> fin_cases k <;> simp [conjTrans]
     rw [hct]; simp,
   by
     have hct : conjTrans (-(1 : Matrix (Fin 2) (Fin 2) (RI R))) = -1 := by
       ext j k; fin_cases j <;> fin_cases k <;> simp [conjTrans]
     rw [hct]; simp⟩

lemma archimedean_trace_rec {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c)) :
    let r : ℚ := c.re ^ 2 + c.im ^ 2
    let A : Matrix (Fin 3) (Fin 3) (RI ℚ) :=
      (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1 * (blockDiag1 (matU2NegOne ℚ)).1
    let u : ℕ → ℚ := fun n => (-1 : ℚ) ^ n * ((Matrix.trace (A ^ n)).re - 1)
    (Matrix.trace (1 : Matrix (Fin 3) (Fin 3) (RI ℚ))).re = 3 ∧
    (Matrix.trace A).re = -1 - 4 * r ∧
    (A - 1) * (A ^ 2 + qiToRI ℚ ⟨2 + 4 * r, 0⟩ • A + 1) = 0 ∧
    (Matrix.trace (A ^ 2)).re = 1 + ((2 + 4 * r) ^ 2 - 2) ∧
    ∀ n : ℕ, u (n + 2) = (2 + 4 * r) * u (n + 1) - u n := by
  intro r A u
  have hcc : c * conjQI c = ⟨r, 0⟩ := QI.ext (by simp [r]; ring) (by simp; ring)
  have hdr : d.re = r := by
    have h := congrArg QI.re hcd
    rw [hcc] at h
    have h2 : ((2 : QI) * ⟨r, 0⟩).re = 2 * r := by
      change (2 : ℚ) * r - 0 * 0 = 2 * r; ring
    rw [QI.add_re, conjQI_re, h2] at h
    linarith
  let cQ : RI ℚ := qiToRI ℚ c
  let ccQ : RI ℚ := qiToRI ℚ (conjQI c)
  let rQ : RI ℚ := ⟨r, 0⟩
  have hccQ : cQ * ccQ = rQ := by
    apply RI.ext <;> simp [cQ, ccQ, rQ, qiToRI, r] <;> ring
  have hA_exp : A = !![-(1 : RI ℚ) - 2 * rQ, -2 * rQ, -2 * cQ;
                       -2 * rQ, 1 - 2 * rQ, -2 * cQ;
                       -2 * ccQ, -2 * ccQ, -1] := by
    have hD : (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1 =
        leviBasisMat (R := ℚ) c d * Matrix.diagonal ![-(1 : RI ℚ), 1, -1] *
          leviBasisInv (R := ℚ) c d := by
      change leviBasisMat c d *
        Matrix.diagonal ![(-1 : (RI ℚ)ˣ).val, 1, (Units.map conjRI.toMonoidHom (-1 : (RI ℚ)ˣ)).inv] *
        leviBasisInv c d = _
      have hD0 : Matrix.diagonal
          ![(-1 : (RI ℚ)ˣ).val, 1, (Units.map conjRI.toMonoidHom (-1 : (RI ℚ)ˣ)).inv] =
          Matrix.diagonal ![-(1 : RI ℚ), 1, -1] := by
        ext j k; fin_cases j <;> fin_cases k <;> rfl
      rw [hD0]
    have hS : (blockDiag1 (matU2NegOne ℚ)).1 = Matrix.diagonal ![(1 : RI ℚ), -1, -1] := by
      rw [blockDiag1_val]
      ext j k; fin_cases j <;> fin_cases k <;> simp [blockDiag1Raw, matU2NegOne]
    have hBD : leviBasisMat (R := ℚ) c d * Matrix.diagonal ![-(1 : RI ℚ), 1, -1] =
        !![-(1 : RI ℚ), cQ, -(1 + qiToRI ℚ d);
           -1, cQ, -(qiToRI ℚ d - 1);
           0, 1, -(2 * ccQ)] := by
      ext j k; rw [Matrix.mul_diagonal]
      fin_cases j <;> fin_cases k <;> simp [leviBasisMat, cQ, ccQ, conjRI_qiToRI]
    have h12 : (2 : QI)⁻¹ = ⟨1 / 2, 0⟩ := by
      apply mul_left_cancel₀ (two_ne_zero' QI)
      rw [mul_inv_cancel₀ two_ne_zero]
      exact QI.ext (by change (1 : ℚ) = 2 * (1 / 2) - 0 * 0; norm_num)
        (by change (0 : ℚ) = 2 * 0 + 0 * (1 / 2); norm_num)
    have h2re : (2 : RI ℚ).re = 2 := rfl
    have h2im : (2 : RI ℚ).im = 0 := rfl
    have hM1 : leviBasisMat (R := ℚ) c d * Matrix.diagonal ![-(1 : RI ℚ), 1, -1] *
        leviBasisInv (R := ℚ) c d =
        !![-(1 : RI ℚ) - 2 * rQ, 2 * rQ, 2 * cQ;
           -2 * rQ, -1 + 2 * rQ, 2 * cQ;
           -2 * ccQ, 2 * ccQ, 1] := by
      rw [hBD]
      ext j k; fin_cases j <;> fin_cases k <;> apply RI.ext <;>
        simp [leviBasisInv, Matrix.mul_apply, Fin.sum_univ_three,
          cQ, ccQ, rQ, qiToRI, h12, hdr, r, h2re, h2im] <;> ring
    change (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1 * (blockDiag1 (matU2NegOne ℚ)).1 = _
    rw [hD, hM1, hS]
    ext j k; rw [Matrix.mul_diagonal]
    fin_cases j <;> fin_cases k <;> simp ; all_goals try ring
  have hA2_exp : A ^ 2 =
      !![(1 : RI ℚ) + 8 * rQ + 8 * rQ ^ 2, 4 * rQ + 8 * rQ ^ 2, 4 * cQ + 8 * rQ * cQ;
         4 * rQ + 8 * rQ ^ 2, 1 + 8 * rQ ^ 2, 8 * rQ * cQ;
         4 * ccQ + 8 * rQ * ccQ, 8 * rQ * ccQ, 1 + 8 * rQ] := by
    have hccQ' : ccQ * cQ = rQ := by rw [mul_comm, hccQ]
    rw [sq, hA_exp]
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals ring_nf; (try simp only [hccQ, hccQ']); (try ring)
  have htr1 : (Matrix.trace (1 : Matrix (Fin 3) (Fin 3) (RI ℚ))).re = 3 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.one_apply_eq,
      RI.add_re, RI.one_re]
    norm_num
  have htrA : (Matrix.trace A).re = -1 - 4 * r := by
    rw [hA_exp]
    have h2re : (2 : RI ℚ).re = 2 := rfl
    have h2im : (2 : RI ℚ).im = 0 := rfl
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rQ, h2re, h2im]; ring
  have hpoly : (A - 1) * (A ^ 2 + qiToRI ℚ ⟨2 + 4 * r, 0⟩ • A + 1) = 0 := by
    have hsQ : qiToRI ℚ ⟨2 + 4 * r, 0⟩ = 2 + 4 * rQ := by
      have h2re : (2 : RI ℚ).re = 2 := rfl
      have h2im : (2 : RI ℚ).im = 0 := rfl
      have h4re : (4 : RI ℚ).re = 4 := rfl
      have h4im : (4 : RI ℚ).im = 0 := rfl
      apply RI.ext <;> simp [qiToRI, rQ, h2re, h2im, h4re, h4im]
    have hfac2 : A ^ 2 + qiToRI ℚ ⟨2 + 4 * r, 0⟩ • A + 1 =
        !![(0 : RI ℚ), 0, 0;
           0, 4, -4 * cQ;
           0, -4 * ccQ, 4 * rQ] := by
      rw [hA2_exp, hsQ, hA_exp]
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [smul_eq_mul] <;> ring
    have hccQ' : ccQ * cQ = rQ := by rw [mul_comm, hccQ]
    rw [hfac2, hA_exp]
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals ring_nf; (try simp only [hccQ, hccQ']); (try ring)
  have htrA2 : (Matrix.trace (A ^ 2)).re = 1 + ((2 + 4 * r) ^ 2 - 2) := by
    rw [hA2_exp]
    have h8re : (8 : RI ℚ).re = 8 := rfl
    have h8im : (8 : RI ℚ).im = 0 := rfl
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rQ, sq, h8re, h8im]; ring
  have hu0 : u 0 = 2 := by simp only [u, pow_zero, one_mul, htr1]; norm_num
  have hu1 : u 1 = 2 + 4 * r := by simp only [u, pow_one, htrA]; ring
  have hu2 : u 2 = (2 + 4 * r) * u 1 - u 0 := by
    rw [hu0, hu1]; simp only [u, htrA2]; ring
  have hrec : ∀ n : ℕ, u (n + 2) = (2 + 4 * r) * u (n + 1) - u n := by
    have hstep : ∀ n : ℕ, u (n + 3) + u (n + 2) =
        (2 + 4 * r) * (u (n + 2) + u (n + 1)) - (u (n + 1) + u n) := by
      intro n
      have hmul : A ^ n * ((A - 1) * (A ^ 2 + qiToRI ℚ ⟨2 + 4 * r, 0⟩ • A + 1)) = 0 := by
        rw [hpoly, mul_zero]
      have hexp : A ^ (n + 3) - A ^ (n + 2) +
          qiToRI ℚ ⟨2 + 4 * r, 0⟩ • (A ^ (n + 2) - A ^ (n + 1)) +
          (A ^ (n + 1) - A ^ n) = 0 := by
        have : A ^ n * ((A - 1) * (A ^ 2 + qiToRI ℚ ⟨2 + 4 * r, 0⟩ • A + 1)) =
            A ^ (n + 3) - A ^ (n + 2) +
            qiToRI ℚ ⟨2 + 4 * r, 0⟩ • (A ^ (n + 2) - A ^ (n + 1)) +
            (A ^ (n + 1) - A ^ n) := by
          let s : RI ℚ := qiToRI ℚ ⟨2 + 4 * r, 0⟩
          have hp1 : A ^ (n + 1) = A ^ n * A := pow_succ A n
          have hp2 : A ^ (n + 2) = A ^ n * (A * A) := by rw [pow_succ, hp1, mul_assoc]
          have hp3 : A ^ (n + 3) = A ^ n * (A * (A * A)) := by
            rw [pow_succ, hp2, mul_assoc, mul_assoc]
          change A ^ n * ((A - 1) * (A ^ 2 + s • A + 1)) =
            A ^ (n + 3) - A ^ (n + 2) + s • (A ^ (n + 2) - A ^ (n + 1)) + (A ^ (n + 1) - A ^ n)
          rw [hp3, hp2, hp1, sq]
          simp only [mul_add, sub_mul, mul_sub, mul_one, one_mul,
            Algebra.mul_smul_comm, smul_sub]
        rwa [← this]
      have htr := congrArg (fun M => (Matrix.trace M).re) hexp
      have hsm : ∀ M : Matrix (Fin 3) (Fin 3) (RI ℚ),
          (Matrix.trace (qiToRI ℚ ⟨2 + 4 * r, 0⟩ • M)).re =
            (2 + 4 * r) * (Matrix.trace M).re := fun M => by
        simp [Matrix.trace, Fin.sum_univ_three, qiToRI, smul_eq_mul]; ring
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_zero, RI.add_re, RI.sub_re,
        RI.zero_re, hsm] at htr
      have hpow : ∀ k, (-1 : ℚ) ^ (n + k) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := fun k => pow_add _ n k
      simp only [u, hpow 3, hpow 2, hpow 1]
      linear_combination (-1 : ℚ) ^ (n + 3) * htr
    intro n
    induction n with
    | zero => exact hu2
    | succ k ih =>
      have hs' := hstep k
      linarith
  exact ⟨htr1, htrA, hpoly, htrA2, hrec⟩

lemma archimedean_forces_c_zero {c d : QI}
    (hcd : d + conjQI d = 2 * (c * conjQI c))
    (v0 : InfinitePlace ℚ)
    (Kinf : Subgroup (MatU3 v0.Completion))
    (hKcomp : IsCompact (Kinf : Set (MatU3 v0.Completion)))
    (hm : leviDiagHom hcd (-1 : (RI v0.Completion)ˣ) ∈ Kinf)
    (hs : blockDiag1 (matU2NegOne v0.Completion) ∈ Kinf) :
    c = 0 := by
  let r : ℚ := c.re ^ 2 + c.im ^ 2
  let A : Matrix (Fin 3) (Fin 3) (RI ℚ) :=
    (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1 * (blockDiag1 (matU2NegOne ℚ)).1
  let u : ℕ → ℚ := fun n => (-1 : ℚ) ^ n * ((Matrix.trace (A ^ n)).re - 1)
  obtain ⟨htr1, htrA0, -, -, hrec0⟩ := archimedean_trace_rec hcd
  have htrA : (Matrix.trace A).re = -1 - 4 * r := htrA0
  have hrec : ∀ n : ℕ, u (n + 2) = (2 + 4 * r) * u (n + 1) - u n := hrec0
  have hu0 : u 0 = 2 := by simp only [u, pow_zero, one_mul, htr1]; norm_num
  have hu1 : u 1 = 2 + 4 * r := by simp only [u, pow_one, htrA]; ring
  by_contra hc_ne
  have hr_pos : 0 < r := QI.normSq_pos hc_ne
  have hdiff : ∀ n : ℕ, 2 ≤ u n ∧ 4 * r ≤ u (n + 1) - u n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hu0], by rw [hu0, hu1]; linarith⟩
    | succ k ih =>
      have huk1 : 2 ≤ u (k + 1) := by linarith [ih.1, ih.2]
      refine ⟨huk1, ?_⟩
      rw [hrec k]
      nlinarith [ih.2, huk1, hr_pos]
  have hlin : ∀ n : ℕ, 2 + 4 * r * (n : ℚ) ≤ u n := by
    intro n
    induction n with
    | zero => simp [hu0]
    | succ k ih =>
      push_cast
      linarith [(hdiff k).2, ih]
  let hv := rat_infPlace_isReal v0
  let eR : v0.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have heR_cont : Continuous eR :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous
  let trFun : MatU3 v0.Completion → ℝ := fun g => eR (Matrix.trace g.1).re
  have htr_cont : Continuous trFun :=
    heR_cont.comp (RI.continuous_re.comp (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).comp ((continuous_apply j).comp continuous_matU_val)))
  obtain ⟨C, hC⟩ := (hKcomp.image htr_cont).isBounded.subset_closedBall 0
  let Av : MatU3 v0.Completion :=
    leviDiagHom hcd (-1 : (RI v0.Completion)ˣ) * blockDiag1 (matU2NegOne v0.Completion)
  have hAv_mem : ∀ n : ℕ, Av ^ n ∈ Kinf := fun n => Kinf.pow_mem (Kinf.mul_mem hm hs) n
  have hAv_eq : Av.1 = A.map (RI.mapRingHom (algebraMap ℚ v0.Completion)) := by
    let φQ : ℚ →ₐ[ℚ] v0.Completion := Algebra.ofId ℚ v0.Completion
    have hqmap : ∀ z : QI, RI.mapRingHom (algebraMap ℚ v0.Completion) (qiToRI ℚ z) =
        qiToRI v0.Completion z := fun z => RI.mapRingHom_qiToRI φQ z
    have h1 : (leviDiagHom hcd (-1 : (RI v0.Completion)ˣ)).1 =
        (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1.map
          (RI.mapRingHom (algebraMap ℚ v0.Completion)) := by
      let DQ : Matrix (Fin 3) (Fin 3) (RI ℚ) :=
        Matrix.diagonal ![(-1 : (RI ℚ)ˣ).val, 1, (Units.map conjRI.toMonoidHom (-1 : (RI ℚ)ˣ)).inv]
      let Dv : Matrix (Fin 3) (Fin 3) (RI v0.Completion) :=
        Matrix.diagonal ![(-1 : (RI v0.Completion)ˣ).val, 1,
          (Units.map conjRI.toMonoidHom (-1 : (RI v0.Completion)ˣ)).inv]
      change leviBasisMat c d * Dv * leviBasisInv c d =
        (leviBasisMat c d * DQ * leviBasisInv c d).map
          (RI.mapRingHom (algebraMap ℚ v0.Completion))
      have hmm : ∀ X Y : Matrix (Fin 3) (Fin 3) (RI ℚ),
          (X * Y).map (RI.mapRingHom (algebraMap ℚ v0.Completion)) =
            X.map (RI.mapRingHom (algebraMap ℚ v0.Completion)) *
              Y.map (RI.mapRingHom (algebraMap ℚ v0.Completion)) := fun X Y => by
        simpa only [RingHom.mapMatrix_apply] using
          (RI.mapRingHom (algebraMap ℚ v0.Completion)).mapMatrix.map_mul X Y
      rw [hmm, hmm]
      congr 1; congr 1
      · ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisMat, map_add, map_sub, map_mul, map_one, map_zero, map_ofNat,
            conjRI_qiToRI, hqmap]
      · ext j k; rw [Matrix.map_apply]; fin_cases j <;> fin_cases k
        · change (-1 : RI v0.Completion) =
            RI.mapRingHom (algebraMap ℚ v0.Completion) (-1)
          rw [map_neg, map_one]
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_one (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · exact (map_zero (RI.mapRingHom (algebraMap ℚ v0.Completion))).symm
        · change conjRI (-1 : RI v0.Completion) =
            RI.mapRingHom (algebraMap ℚ v0.Completion) (conjRI (-1 : RI ℚ))
          apply RI.ext
          · change (-1 : v0.Completion) = algebraMap ℚ v0.Completion (-1)
            rw [map_neg, map_one]
          · change -(-(0 : v0.Completion)) = algebraMap ℚ v0.Completion (-(-(0 : ℚ)))
            simp only [neg_zero, map_zero]
      · ext j k; fin_cases j <;> fin_cases k <;>
          simp [leviBasisInv, map_add, map_sub, map_mul, map_one, map_zero,
            conjRI_qiToRI, hqmap]
    have h2 : (blockDiag1 (matU2NegOne v0.Completion)).1 =
        (blockDiag1 (matU2NegOne ℚ)).1.map (RI.mapRingHom (algebraMap ℚ v0.Completion)) := by
      rw [blockDiag1_val, blockDiag1_val]
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [blockDiag1Raw, matU2NegOne, map_one, map_zero, map_neg]
    rw [MatU3.mul_val, h1, h2]
    simpa only [RingHom.mapMatrix_apply] using
      ((RI.mapRingHom (algebraMap ℚ v0.Completion)).mapMatrix.map_mul
        (leviDiagHom (R := ℚ) hcd (-1 : (RI ℚ)ˣ)).1 (blockDiag1 (matU2NegOne ℚ)).1).symm
  have htr_pow : ∀ n : ℕ, |trFun (Av ^ n)| ≤ C := fun n => by
    have hmemC : trFun (Av ^ n) ∈ Metric.closedBall (0 : ℝ) C := hC ⟨Av ^ n, hAv_mem n, rfl⟩
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmemC
  have htr_val : ∀ n : ℕ, trFun (Av ^ n) = ((Matrix.trace (A ^ n)).re : ℝ) := by
    intro n
    have hpow_gen : ∀ (G : MatU3 v0.Completion) (B0 : Matrix (Fin 3) (Fin 3) (RI ℚ))
        (f0 : RI ℚ →+* RI v0.Completion),
        G.1 = B0.map f0 → ∀ m : ℕ, (G ^ m).1 = (B0 ^ m).map f0 := by
      intro G B0 f0 hG m
      induction m with
      | zero =>
        rw [pow_zero, pow_zero]
        ext j k; rw [MatU3.one_val, Matrix.map_apply]
        by_cases hjk : j = k
        · subst hjk; simp only [Matrix.one_apply_eq]; exact (map_one f0).symm
        · simp only [Matrix.one_apply_ne hjk]; exact (map_zero f0).symm
      | succ k ih =>
        rw [pow_succ, pow_succ, MatU3.mul_val, ih, hG]
        simpa only [RingHom.mapMatrix_apply] using (f0.mapMatrix.map_mul (B0 ^ k) B0).symm
    have htr_gen : ∀ (M1 : Matrix (Fin 3) (Fin 3) (RI v0.Completion))
        (M0 : Matrix (Fin 3) (Fin 3) (RI ℚ)),
        M1 = M0.map (RI.mapRingHom (algebraMap ℚ v0.Completion)) →
        eR (Matrix.trace M1).re = ((Matrix.trace M0).re : ℝ) := by
      intro M1 M0 hM; rw [hM]
      have hre : (Matrix.trace (M0.map (RI.mapRingHom (algebraMap ℚ v0.Completion)))).re =
          algebraMap ℚ v0.Completion (Matrix.trace M0).re := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, map_add]
      rw [hre]
      exact map_ratCast (eR.toRingHom.comp (algebraMap ℚ v0.Completion)) _
    exact htr_gen (Av ^ n).1 (A ^ n)
      (hpow_gen Av A (RI.mapRingHom (algebraMap ℚ v0.Completion)) hAv_eq n)
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 + 1) / (4 * (r : ℝ)))
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have hlb_q : ∀ (q : ℚ), 2 + 4 * r * (N : ℚ) ≤ (-1 : ℚ) ^ N * (q - 1) →
      (1 : ℝ) + 4 * (r : ℝ) * (N : ℝ) ≤ |(q : ℝ)| := fun q hq => by
    have hqR : (2 : ℝ) + 4 * (r : ℝ) * (N : ℝ) ≤ ((-1 : ℝ) ^ N) * ((q : ℝ) - 1) := by
      exact_mod_cast hq
    have h1 : |((-1 : ℝ) ^ N) * ((q : ℝ) - 1)| = |(q : ℝ) - 1| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : (2 : ℝ) + 4 * (r : ℝ) * (N : ℝ) ≤ |(q : ℝ) - 1| :=
      h1 ▸ hqR.trans (le_abs_self _)
    have h3 : |(q : ℝ) - 1| ≤ |(q : ℝ)| + 1 := by
      have := abs_sub (q : ℝ) (1 : ℝ); rwa [abs_one] at this
    linarith
  have hlb : (1 : ℝ) + 4 * (r : ℝ) * (N : ℝ) ≤ |((Matrix.trace (A ^ N)).re : ℝ)| :=
    hlb_q (Matrix.trace (A ^ N)).re (hlin N)
  have hub : |((Matrix.trace (A ^ N)).re : ℝ)| ≤ C := by rw [← htr_val N]; exact htr_pow N
  have h4r : (0 : ℝ) < 4 * (r : ℝ) := by linarith
  have hmulN : max C 0 + 1 < (N : ℝ) * (4 * (r : ℝ)) := (div_lt_iff₀ h4r).mp hN
  linarith [le_max_left C 0]

lemma padic5_contradiction {d : QI}
    (hcd : d + conjQI d = 2 * ((0 : QI) * conjQI 0))
    (K5 : Subgroup (MatU3 ℚ_[5]))
    (hK5_comp : IsCompact (K5 : Set (MatU3 ℚ_[5])))
    (hK5_orth : ∀ g' ∈ k5Prime, blockDiag1 g' ∈ K5)
    (hK5_levi : ∀ u1 u2 : ℚ_[5], ‖u1‖ = 1 → ‖u2‖ = 1 →
      ∀ u : (RI ℚ_[5])ˣ, u.val = split5Inv u1 u2 → leviDiagHom hcd u ∈ K5) :
    False := by
  have hdr : d.re = 0 := by
    have h := congrArg QI.re hcd
    simp only [QI.add_re, conjQI_re, zero_mul, mul_zero, QI.zero_re] at h
    linarith
  have hd_conj : split5Fst (conjRI (qiToRI ℚ_[5] d)) = -split5Fst (qiToRI ℚ_[5] d) := by
    simp [split5Fst, qiToRI, hdr]
  set d1 : ℚ_[5] := split5Fst (qiToRI ℚ_[5] d)
  let S3 : Set (Matrix (Fin 3) (Fin 3) ℚ_[5]) :=
    (fun g : MatU3 ℚ_[5] => g.1.map split5Fst) '' (K5 : Set (MatU3 ℚ_[5]))
  have hS3_1 : (1 : Matrix (Fin 3) (Fin 3) ℚ_[5]) ∈ S3 :=
    ⟨1, K5.one_mem, by ext j k; fin_cases j <;> fin_cases k <;> simp⟩
  have hS3_mul : ∀ A ∈ S3, ∀ B ∈ S3, A * B ∈ S3 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, K5.mul_mem ha hb, by simp [← RingHom.mapMatrix_apply]⟩
  have hfst_cont : Continuous split5Fst :=
    RI.continuous_re.add (continuous_const.mul RI.continuous_im)
  have hS3_comp : IsCompact S3 :=
    hK5_comp.image (continuous_pi fun j => continuous_pi fun k =>
      hfst_cont.comp ((continuous_apply k).comp ((continuous_apply j).comp continuous_matU_val)))
  have h2norm : ‖(2 : ℚ_[5])‖ = 1 := padic_norm_int_eq_one 2 (by omega)
  have hhalf_norm : ‖((2 : ℚ_[5])⁻¹)‖ = 1 := by rw [norm_inv, h2norm, inv_one]
  let mkUnit : ∀ u1 u2 : ℚ_[5], u1 ≠ 0 → u2 ≠ 0 → (RI ℚ_[5])ˣ := fun u1 u2 h1 h2 =>
    { val := split5Inv u1 u2
      inv := split5Inv u1⁻¹ u2⁻¹
      val_inv := by
        rw [← split5Inv_mul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2,
          ← split5Inv_fst_snd 1, map_one, map_one]
      inv_val := by
        rw [← split5Inv_mul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2,
          ← split5Inv_fst_snd 1, map_one, map_one] }
  let uA := mkUnit 2 1 (by norm_num) one_ne_zero
  let uB := mkUnit 1 (2 : ℚ_[5])⁻¹ one_ne_zero (inv_ne_zero (by norm_num))
  have hmA : leviDiagHom hcd uA ∈ K5 := hK5_levi 2 1 h2norm norm_one uA rfl
  have hmB : leviDiagHom hcd uB ∈ K5 := hK5_levi 1 2⁻¹ norm_one hhalf_norm uB rfl
  obtain ⟨g5, hg5, hg5_mat⟩ := mem_k5Prime_unip
  have hh5 : blockDiag1 g5 ∈ K5 := hK5_orth g5 hg5
  let B5 : Matrix (Fin 3) (Fin 3) ℚ_[5] := !![1, 0, 1 + d1; 1, 0, d1 - 1; 0, 1, 0]
  let B5i : Matrix (Fin 3) (Fin 3) ℚ_[5] :=
    !![(1 - d1) / 2, (1 + d1) / 2, 0; 0, 0, 1; 1 / 2, -(1 / 2), 0]
  have hmapB : (leviBasisMat (R := ℚ_[5]) 0 d).map split5Fst = B5 := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [leviBasisMat, B5, map_add, map_sub, map_zero, map_one, d1, qiToRI]
  have hmapBi : (leviBasisInv (R := ℚ_[5]) 0 d).map split5Fst = B5i := by
    have hhalf : split5Fst (qiToRI ℚ_[5] (2 : QI)⁻¹) = (2 : ℚ_[5])⁻¹ := by
      have h12 : (2 : QI)⁻¹ = ⟨1 / 2, 0⟩ := by
        apply mul_left_cancel₀ (two_ne_zero' QI)
        rw [mul_inv_cancel₀ two_ne_zero]
        exact QI.ext (by change (1 : ℚ) = 2 * (1 / 2) - 0 * 0; norm_num)
          (by change (0 : ℚ) = 2 * 0 + 0 * (1 / 2); norm_num)
      rw [h12]; simp [split5Fst, qiToRI]
    have hd_conj' : split5Fst (qiToRI ℚ_[5] (conjQI d)) = -d1 := by
      rw [← conjRI_qiToRI]; exact hd_conj
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [leviBasisInv, B5i, hhalf, hd_conj', map_add, map_sub, map_mul, map_zero, map_one] <;>
      ring
  have hmapH : (blockDiag1 g5).1.map split5Fst =
      !![(1 : ℚ_[5]), 0, 0; 0, 1 / 5, 0; 0, -(1 / 5), 1] *
      !![(1 : ℚ_[5]), 0, 0; 0, 1, 1; 0, 0, 1] *
      !![(1 : ℚ_[5]), 0, 0; 0, 5, 0; 0, 1, 1] := by
    have hEntry : ∀ a b : Fin 2, split5Fst (g5.1 a b) =
        (matP2 * !![(1 : ℚ_[5]), 1; 0, 1] * matP2Inv) a b := fun a b =>
      congr_fun (congr_fun hg5_mat a) b
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [blockDiag1_val, blockDiag1Raw, hEntry, matP2, matP2Inv, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]
  have hmapLevi : ∀ (u : (RI ℚ_[5])ˣ) (a c0 : ℚ_[5]),
      split5Fst u.val = a → split5Fst (Units.map conjRI.toMonoidHom u).inv = c0 →
      (leviDiagHom hcd u).1.map split5Fst = B5 * Matrix.diagonal ![a, 1, c0] * B5i := by
    intro u a c0 ha hc0
    let Du : Matrix (Fin 3) (Fin 3) (RI ℚ_[5]) :=
      Matrix.diagonal ![u.val, 1, (Units.map conjRI.toMonoidHom u).inv]
    change (leviBasisMat 0 d * Du * leviBasisInv 0 d).map split5Fst = _
    have hmm : ∀ X Y : Matrix (Fin 3) (Fin 3) (RI ℚ_[5]),
        (X * Y).map split5Fst = X.map split5Fst * Y.map split5Fst := fun X Y => by
      simpa only [RingHom.mapMatrix_apply] using split5Fst.mapMatrix.map_mul X Y
    rw [hmm, hmm, hmapB, hmapBi]
    congr 1; congr 1
    ext j k; fin_cases j <;> fin_cases k
    · exact ha
    · exact map_zero split5Fst
    · exact map_zero split5Fst
    · exact map_zero split5Fst
    · exact map_one split5Fst
    · exact map_zero split5Fst
    · exact map_zero split5Fst
    · exact map_zero split5Fst
    · exact hc0
  have ht1_norm : ‖(4 : ℚ_[5]) + (1 + d1) / 10‖ ≤ 1 := by
    have hmem : ((leviDiagHom hcd uA * blockDiag1 g5).1.map split5Fst) ∈ S3 :=
      ⟨_, K5.mul_mem hmA hh5, rfl⟩
    have htr := padic_trace_norm_le_one S3 hS3_1 hS3_mul hS3_comp hmem
    have heval : Matrix.trace ((leviDiagHom hcd uA * blockDiag1 g5).1.map split5Fst) =
        4 + (1 + d1) / 10 := by
      have hm1 : (leviDiagHom hcd uA).1.map split5Fst =
          B5 * Matrix.diagonal ![(2 : ℚ_[5]), 1, 1] * B5i := by
        refine hmapLevi uA 2 1 (by simp [uA, mkUnit, split5Fst_inv]) ?_
        change split5Fst (conjRI (split5Inv 2⁻¹ 1⁻¹)) = 1
        rw [split5Inv_conj, split5Fst_inv, inv_one]
      change Matrix.trace (((leviDiagHom hcd uA).1 * (blockDiag1 g5).1).map split5Fst) = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hm1, hmapH]
      simp [B5, B5i, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      ring
    rwa [heval] at htr
  have ht2_norm : ‖(4 : ℚ_[5]) + (1 - d1) / 10‖ ≤ 1 := by
    have hmem : ((leviDiagHom hcd uB * blockDiag1 g5).1.map split5Fst) ∈ S3 :=
      ⟨_, K5.mul_mem hmB hh5, rfl⟩
    have htr := padic_trace_norm_le_one S3 hS3_1 hS3_mul hS3_comp hmem
    have heval : Matrix.trace ((leviDiagHom hcd uB * blockDiag1 g5).1.map split5Fst) =
        4 + (1 - d1) / 10 := by
      have hm2 : (leviDiagHom hcd uB).1.map split5Fst =
          B5 * Matrix.diagonal ![(1 : ℚ_[5]), 1, 2] * B5i := by
        refine hmapLevi uB 1 2 (by simp [uB, mkUnit, split5Fst_inv]) ?_
        change split5Fst (conjRI (split5Inv 1⁻¹ (2⁻¹)⁻¹)) = 2
        rw [split5Inv_conj, split5Fst_inv, inv_inv]
      change Matrix.trace (((leviDiagHom hcd uB).1 * (blockDiag1 g5).1).map split5Fst) = _
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hm2, hmapH]
      simp [B5, B5i, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      ring
    rwa [heval] at htr
  have h15_le : ‖(1 / 5 : ℚ_[5])‖ ≤ 1 := by
    have hid : (1 / 5 : ℚ_[5]) =
        ((4 : ℚ_[5]) + (1 + d1) / 10) + ((4 : ℚ_[5]) + (1 - d1) / 10) + (-(8 : ℚ_[5])) := by
      ring
    rw [hid]
    have hsum : ‖((4 : ℚ_[5]) + (1 + d1) / 10) + ((4 : ℚ_[5]) + (1 - d1) / 10)‖ ≤ 1 :=
      (Padic.nonarchimedean _ _).trans (max_le ht1_norm ht2_norm)
    have h8 : ‖(-(8 : ℚ_[5]))‖ ≤ 1 := by
      rw [norm_neg]; exact padic_norm_int_le_one 8
    exact (Padic.nonarchimedean _ _).trans (max_le hsum h8)
  have h15_eq : ‖(1 / 5 : ℚ_[5])‖ = 5 := by
    rw [one_div, norm_inv, show (5 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by norm_num, Padic.norm_p, inv_inv]; norm_num
  linarith

lemma mapHom_leviDiagHom_algEquiv {R1 R2 : Type*} [CommRing R1] [Algebra ℚ R1]
    [CommRing R2] [Algebra ℚ R2] (e : R1 ≃ₐ[ℚ] R2) {d : QI}
    (hcd : d + conjQI d = 2 * ((0 : QI) * conjQI 0)) (u : (RI R2)ˣ) :
    MatU.mapHom eps3_sq e.toRingHom
      (leviDiagHom hcd (Units.map (RI.mapRingHom e.symm.toRingHom).toMonoidHom u)) =
      leviDiagHom hcd u := by
  apply Subtype.ext
  let f : RI R1 →+* RI R2 := RI.mapRingHom e.toRingHom
  let fs : RI R2 →+* RI R1 := RI.mapRingHom e.symm.toRingHom
  let u1 : (RI R1)ˣ := Units.map fs.toMonoidHom u
  let D1 : Matrix (Fin 3) (Fin 3) (RI R1) :=
    Matrix.diagonal ![u1.val, 1, (Units.map conjRI.toMonoidHom u1).inv]
  let D2 : Matrix (Fin 3) (Fin 3) (RI R2) :=
    Matrix.diagonal ![u.val, 1, (Units.map conjRI.toMonoidHom u).inv]
  have hmm : ∀ X Y : Matrix (Fin 3) (Fin 3) (RI R1),
      (X * Y).map f = X.map f * Y.map f := fun X Y => by
    ext j k; simp [Matrix.mul_apply, map_sum, map_mul]
  have hcomm : ∀ z : QI, RI.mapRingHom (e : R1 →+* R2) (qiToRI R1 z) = qiToRI R2 z :=
    fun z => RI.mapRingHom_qiToRI e.toAlgHom z
  have hB : (leviBasisMat (R := R1) 0 d).map f = leviBasisMat (R := R2) 0 d := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [f, leviBasisMat, map_add, map_sub, map_zero, map_one, hcomm]
  have hD : D1.map f = D2 := by
    ext j k; rw [Matrix.map_apply]; fin_cases j <;> fin_cases k
    · exact RI.ext (e.apply_symm_apply u.val.re) (e.apply_symm_apply u.val.im)
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact map_one f
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact RI.ext (e.apply_symm_apply u.inv.re)
        ((map_neg e (e.symm u.inv.im)).trans (congrArg Neg.neg (e.apply_symm_apply u.inv.im)))
  have hBi : (leviBasisInv (R := R1) 0 d).map f = leviBasisInv (R := R2) 0 d := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [f, leviBasisInv, map_add, map_sub, map_mul, map_zero, map_one, conjRI_qiToRI, hcomm]
  change (leviBasisMat 0 d * D1 * leviBasisInv 0 d).map f =
    leviBasisMat 0 d * D2 * leviBasisInv 0 d
  rw [hmm, hmm, hB, hD, hBi]

lemma padic5_levi_mem {S : HyperbolicSplitting flagMain}
    {K : Subgroup (UnitaryPoints (F := ℚ) formB AdeleQ)}
    (hgood : IsGoodMaximalCompact (F := ℚ) formB S K) {d : QI}
    (hcd : d + conjQI d = 2 * ((0 : QI) * conjQI 0))
    (hxB : xBlock S Set.univ 0 = Submodule.span QI {vecB1})
    (hyB : yBlock S Set.univ 0 = Submodule.span QI {![1 + d, d - 1, 2 * conjQI 0]})
    (hcB : centralBlock S Set.univ = Submodule.span QI {![0, 0, 1]})
    (v5 : HeightOneSpectrum (𝓞 ℚ))
    (Kfin5 : Subgroup (MatU3 (v5.adicCompletion ℚ)))
    (hK5_fin : ∀ u : (RI (v5.adicCompletion ℚ))ˣ,
      (u3Equiv AdeleQ).symm (insertFinMat eps3_sq v5 (leviDiagHom hcd u)) ∈ K →
        leviDiagHom hcd u ∈ Kfin5)
    (e5 : v5.adicCompletion ℚ ≃A[ℚ] ℚ_[5]) :
    ∀ u1 u2 : ℚ_[5], ‖u1‖ = 1 → ‖u2‖ = 1 →
      ∀ u : (RI ℚ_[5])ˣ, u.val = split5Inv u1 u2 →
        leviDiagHom hcd u ∈ Kfin5.map (MatU.mapHom eps3_sq e5.toRingHom) := by
  let sp : Subgroup (ℚ_[5]ˣ × ℚ_[5]ˣ) :=
    { carrier := {p | ‖(p.1 : ℚ_[5])‖ = 1 ∧ ‖(p.2 : ℚ_[5])‖ = 1}
      one_mem' := ⟨norm_one, norm_one⟩
      mul_mem' := fun ha hb => ⟨by simp [norm_mul, ha.1, hb.1], by simp [norm_mul, ha.2, hb.2]⟩
      inv_mem' := fun ha => ⟨by simp [norm_inv, ha.1], by simp [norm_inv, ha.2]⟩ }
  let toRI5 : ℚ_[5]ˣ × ℚ_[5]ˣ →* (RI ℚ_[5])ˣ :=
    { toFun := fun p =>
        { val := split5Inv p.1.val p.2.val
          inv := split5Inv p.1.inv p.2.inv
          val_inv := by rw [← split5Inv_mul, p.1.val_inv, p.2.val_inv,
            ← split5Inv_fst_snd 1, map_one, map_one]
          inv_val := by rw [← split5Inv_mul, p.1.inv_val, p.2.inv_val,
            ← split5Inv_fst_snd 1, map_one, map_one] }
      map_one' := Units.ext (show split5Inv 1 1 = 1 by
        have h1 := split5Inv_fst_snd 1; rwa [map_one, map_one] at h1)
      map_mul' := fun p q => Units.ext (split5Inv_mul _ _ _ _) }
  let toRIv : (RI ℚ_[5])ˣ →* (RI (v5.adicCompletion ℚ))ˣ :=
    Units.map (RI.mapRingHom e5.symm.toRingHom).toMonoidHom
  let ψ : ℚ_[5]ˣ × ℚ_[5]ˣ →* stdLevi (F := ℚ) S Set.univ AdeleQ :=
    { toFun := fun p =>
        ⟨(u3Equiv AdeleQ).symm
          (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 p)))),
         insertFin_mem_stdLevi hcd hxB hyB hcB v5 _⟩
      map_one' := Subtype.ext (by
        change (u3Equiv AdeleQ).symm
          (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 1)))) = 1
        rw [MonoidHom.map_one, MonoidHom.map_one, MonoidHom.map_one, MonoidHom.map_one,
          MulEquiv.map_one])
      map_mul' := fun p q => Subtype.ext (by
        change (u3Equiv AdeleQ).symm
          (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 (p * q))))) =
          (u3Equiv AdeleQ).symm
            (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 p)))) *
          (u3Equiv AdeleQ).symm
            (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 q))))
        rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
          MulEquiv.map_mul]) }
  let sph : Set ℚ_[5] := Metric.sphere (0 : ℚ_[5]) 1
  have hsph : IsCompact sph :=
    (isCompact_closedBall (0 : ℚ_[5]) 1).of_isClosed_subset Metric.isClosed_sphere
      Metric.sphere_subset_closedBall
  let rawMap : sph × sph → MatU3 (v5.adicCompletion ℚ) := fun q =>
    have h1 : (q.1.1 : ℚ_[5]) ≠ 0 := fun h => by
      have := q.1.2; simp [sph, h] at this
    have h2 : (q.2.1 : ℚ_[5]) ≠ 0 := fun h => by
      have := q.2.2; simp [sph, h] at this
    leviDiagHom hcd (toRIv (toRI5 (Units.mk0 q.1.1 h1, Units.mk0 q.2.1 h2)))
  have hraw_cont : Continuous rawMap := by
    have hinv_c : Continuous (fun p : ℚ_[5] × ℚ_[5] => split5Inv p.1 p.2) :=
      RI.continuous_iff.mpr
        ⟨(continuous_fst.add continuous_snd).div_const 2,
         ((continuous_const.mul (continuous_fst.sub continuous_snd)).neg).div_const 2⟩
    have h1c : Continuous (fun q : sph × sph => q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have h2c : Continuous (fun q : sph × sph => q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have h2ic : Continuous (fun q : sph × sph => (q.2.1)⁻¹) :=
      Continuous.inv₀ h2c fun q h => by have := q.2.2; simp [sph, h] at this
    have huval : Continuous (fun q : sph × sph =>
        RI.mapRingHom e5.symm.toRingHom (split5Inv q.1.1 q.2.1)) :=
      (RI.continuous_mapRingHom e5.symm.continuous).comp (hinv_c.comp (h1c.prodMk h2c))
    have hucinv : Continuous (fun q : sph × sph =>
        RI.mapRingHom e5.symm.toRingHom (conjRI (split5Inv (q.1.1)⁻¹ (q.2.1)⁻¹))) := by
      have h1ic : Continuous (fun q : sph × sph => (q.1.1)⁻¹) :=
        Continuous.inv₀ h1c fun q h => by have := q.1.2; simp [sph, h] at this
      exact (RI.continuous_mapRingHom e5.symm.continuous).comp
        (continuous_conjRI.comp (hinv_c.comp (h1ic.prodMk h2ic)))
    have hdiag : Continuous (fun q : sph × sph =>
        Matrix.diagonal ![RI.mapRingHom e5.symm.toRingHom (split5Inv q.1.1 q.2.1), 1,
          RI.mapRingHom e5.symm.toRingHom (conjRI (split5Inv (q.1.1)⁻¹ (q.2.1)⁻¹))]) :=
      continuous_pi fun j => continuous_pi fun k => by
        fin_cases j <;> fin_cases k
        · exact huval
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact hucinv
    have hmm_c : ∀ {f g : sph × sph → Matrix (Fin 3) (Fin 3) (RI (v5.adicCompletion ℚ))},
        Continuous f → Continuous g → Continuous (fun q => f q * g q) := fun {f g} hf hg =>
      continuous_pi fun j => continuous_pi fun k =>
        show Continuous (fun q => ∑ l : Fin 3, f q j l * g q l k) from
          continuous_finsetSum Finset.univ fun l _ =>
            Continuous.mul ((continuous_apply l).comp ((continuous_apply j).comp hf))
              ((continuous_apply k).comp ((continuous_apply l).comp hg))
    refine continuous_matU_mk
      ((hmm_c (hmm_c (continuous_const (y := leviBasisMat 0 d)) hdiag)
        (continuous_const (y := leviBasisInv 0 d))).congr fun q => ?_)
    change leviBasisMat 0 d * _ * leviBasisInv 0 d = leviBasisMat 0 d * _ * leviBasisInv 0 d
    refine congrArg (· * leviBasisInv 0 d) (congrArg (leviBasisMat 0 d * ·) ?_)
    ext j k; fin_cases j <;> fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact RI.ext rfl (map_neg e5.symm _)
  let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB AdeleQ) :=
    unitaryTopology (F := ℚ) formB AdeleQ
  let _ : TopologicalSpace (stdLevi (F := ℚ) S Set.univ AdeleQ) :=
    @TopologicalSpace.induced _ _ Subtype.val (unitaryTopology (F := ℚ) formB AdeleQ)
  have hsp_comp : IsCompact (sp.map ψ : Set (stdLevi (F := ℚ) S Set.univ AdeleQ)) := by
    have hind : Topology.IsInducing
        (Subtype.val : stdLevi (F := ℚ) S Set.univ AdeleQ → _) := ⟨rfl⟩
    rw [hind.isCompact_iff]
    have himg : Subtype.val '' (sp.map ψ : Set (stdLevi (F := ℚ) S Set.univ AdeleQ)) =
        (fun q : sph × sph => (u3Equiv AdeleQ).symm (insertFinMat eps3_sq v5 (rawMap q))) ''
          (Set.univ : Set (sph × sph)) := by
      ext g; constructor
      · rintro ⟨_, ⟨⟨u1, u2⟩, ⟨h1, h2⟩, rfl⟩, rfl⟩
        let q0 : sph × sph :=
          (⟨u1.val, by simpa [sph] using h1⟩, ⟨u2.val, by simpa [sph] using h2⟩)
        refine ⟨q0, trivial, ?_⟩
        dsimp only [rawMap, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
        exact congrArg (fun p0 : ℚ_[5]ˣ × ℚ_[5]ˣ =>
          (u3Equiv AdeleQ).symm
            (insertFinMat eps3_sq v5 (leviDiagHom hcd (toRIv (toRI5 p0)))))
          (Prod.ext (Units.ext rfl) (Units.ext rfl))
      · rintro ⟨⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩, _, rfl⟩
        have h1 : x1 ≠ 0 := fun h => by simp [sph, h] at hx1
        have h2 : x2 ≠ 0 := fun h => by simp [sph, h] at hx2
        exact ⟨ψ (Units.mk0 x1 h1, Units.mk0 x2 h2),
          ⟨(Units.mk0 x1 h1, Units.mk0 x2 h2),
            ⟨by simpa [sph] using hx1, by simpa [sph] using hx2⟩, rfl⟩, rfl⟩
    rw [himg]
    have _ : CompactSpace sph := isCompact_iff_compactSpace.mp hsph
    have hsymm_gen : ∀ (R0 : Type) [CommRing R0] [Algebra ℚ R0] [TopologicalSpace R0]
        [IsTopologicalRing R0],
        @Continuous (MatU3 R0) (UnitaryPoints (F := ℚ) formB R0)
          instTopMatU (unitaryTopology (F := ℚ) formB R0) (u3Equiv R0).symm :=
      fun R0 _ _ _ _ => by
        let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB R0) :=
          unitaryTopology (F := ℚ) formB R0
        refine (u3Homeo R0).symm.continuous.congr fun x => (u3Equiv R0).injective ?_
        exact ((u3Homeo R0).apply_symm_apply x).trans ((u3Equiv R0).apply_symm_apply x).symm
    have hsymm_c := hsymm_gen AdeleQ
    exact isCompact_univ.image (hsymm_c.comp
      ((continuous_insertFinMat eps3_sq v5).comp hraw_cont))
  have habs := abelian_levi_absorb hgood (sp.map ψ) hsp_comp
  intro u1 u2 hu1 hu2 u hu
  have h1 : u1 ≠ 0 := fun h => by simp [h] at hu1
  have h2 : u2 ≠ 0 := fun h => by simp [h] at hu2
  let p : ℚ_[5]ˣ × ℚ_[5]ˣ := (Units.mk0 u1 h1, Units.mk0 u2 h2)
  have hKmem := habs (ψ p) ⟨p, ⟨hu1, hu2⟩, rfl⟩
  have hfv : leviDiagHom hcd (toRIv (toRI5 p)) ∈ Kfin5 := hK5_fin _ hKmem
  refine ⟨leviDiagHom hcd (toRIv (toRI5 p)), hfv, ?_⟩
  have hu_eq : toRI5 p = u := Units.ext hu.symm
  rw [hu_eq]
  exact mapHom_leviDiagHom_algEquiv e5.toAlgEquiv hcd u

theorem refute_main : ¬ (type_of% @OMA.S_mo_390834.main) := by
  intro hmain
  obtain ⟨S, K, hgood, horth⟩ := hmain ℚ QI finrank_QI conjQI conjQI_ne_refl V3 formB
    isHermitian_formB vecE formB_vecE flagPrime flagMain (fun i => Fin.elim0 i)
    splitPrime kPrime isGoodMaximalCompact_kPrime
  obtain ⟨c, d, hcd, hxB, hyB, hcB⟩ := split_param S
  obtain ⟨KinfU, KfinU, hKprod⟩ := hgood.1
  let Kinf : ∀ v : InfinitePlace ℚ, Subgroup (MatU3 v.Completion) := fun v =>
    (KinfU v).comap (u3Equiv v.Completion).symm.toMonoidHom
  let Kfin : ∀ v : HeightOneSpectrum (𝓞 ℚ), Subgroup (MatU3 (v.adicCompletion ℚ)) := fun v =>
    (KfinU v).comap (u3Equiv (v.adicCompletion ℚ)).symm.toMonoidHom
  have hK_iff : ∀ m : MatU3 AdeleQ,
      (u3Equiv AdeleQ).symm m ∈ K ↔
        (∀ v : InfinitePlace ℚ,
          MatU.mapHom eps3_sq (infPlaceAlgHom v).toRingHom m ∈ Kinf v) ∧
        (∀ v : HeightOneSpectrum (𝓞 ℚ),
          MatU.mapHom eps3_sq (finPlaceAlgHom v).toRingHom m ∈ Kfin v) := by
    intro m; rw [hKprod]
    refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun v => ?_)
    · constructor
      · intro h
        refine h _ ?_
        rw [projectsAlong_iff_mat (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum]
        change u3Equiv _ ((u3Equiv _).symm _) = MatU.mapHom _ _ (u3Equiv _ ((u3Equiv _).symm m))
        simp
      · intro h gv hgv
        rw [projectsAlong_iff_mat (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum] at hgv
        change u3Equiv v.Completion gv =
          MatU.mapHom eps3_sq (infPlaceAlgHom v).toRingHom (u3Equiv AdeleQ ((u3Equiv AdeleQ).symm m))
          at hgv
        rw [MulEquiv.apply_symm_apply] at hgv
        have : gv = (u3Equiv v.Completion).symm
            (MatU.mapHom eps3_sq (infPlaceAlgHom v).toRingHom m) := by
          apply (u3Equiv v.Completion).injective; simpa using hgv
        rw [this]; exact h
    · constructor
      · intro h
        refine h _ ?_
        rw [projectsAlong_iff_mat (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum]
        change u3Equiv _ ((u3Equiv _).symm _) = MatU.mapHom _ _ (u3Equiv _ ((u3Equiv _).symm m))
        simp
      · intro h gv hgv
        rw [projectsAlong_iff_mat (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum] at hgv
        change u3Equiv (v.adicCompletion ℚ) gv =
          MatU.mapHom eps3_sq (finPlaceAlgHom v).toRingHom (u3Equiv AdeleQ ((u3Equiv AdeleQ).symm m))
          at hgv
        rw [MulEquiv.apply_symm_apply] at hgv
        have : gv = (u3Equiv (v.adicCompletion ℚ)).symm
            (MatU.mapHom eps3_sq (finPlaceAlgHom v).toRingHom m) := by
          apply (u3Equiv (v.adicCompletion ℚ)).injective; simpa using hgv
        rw [this]; exact h
  have horth_uniq : ∀ (m' : MatU2 AdeleQ) (g : UnitaryPoints (F := ℚ) formB AdeleQ),
      IsOrthImage (F := ℚ) formB vecE AdeleQ ((u2Equiv AdeleQ).symm m') g →
        g = (u3Equiv AdeleQ).symm (blockDiag1 m') := by
    intro m' g hg
    have hg0 := isOrthImage_of_blockDiag1 AdeleQ m'
    apply (u3Equiv AdeleQ).injective; apply Subtype.ext; ext j k
    let Φ := tensorVecEquiv (LinearEquiv.refl QI V3) AdeleQ
    have hsame : ∀ v : V3, g.1.val (1 ⊗ₜ[ℚ] v) =
        ((u3Equiv AdeleQ).symm (blockDiag1 m')).1.val (1 ⊗ₜ[ℚ] v) := by
      intro v
      have hv : v = (v 0) • vecE + (v - (v 0) • vecE) := (add_sub_cancel _ _).symm
      have hw : v - (v 0) • vecE ∈ Vprime := by rw [mem_Vprime_iff]; simp [vecE]
      have hsc : ∀ (h : UnitaryPoints (F := ℚ) formB AdeleQ) (a : QI) (u : V3),
          h.1.val (1 ⊗ₜ[ℚ] (a • u)) = scalarAction (F := ℚ) AdeleQ a (h.1.val (1 ⊗ₜ[ℚ] u)) :=
        fun h a u => LinearMap.congr_fun (h.2.1 a) (1 ⊗ₜ[ℚ] u)
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_add, map_add, map_add, hsc, hsc, hg.1, hg0.1,
        hg.2 ⟨_, hw⟩, hg0.2 ⟨_, hw⟩]
    have hjk := congr_fun (congrArg Φ (hsame (Pi.single k 1))) j
    dsimp only [Φ, u3Equiv] at hjk
    rw [unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum AdeleQ g,
      unitaryMatMulEquiv_apply_vec (LinearEquiv.refl QI V3) eps3 eps3_sq formB formB_sum AdeleQ,
      MulEquiv.apply_symm_apply] at hjk
    have h1A : tensorVecEquiv (LinearEquiv.refl QI V3) AdeleQ (1 ⊗ₜ[ℚ] Pi.single k (1 : QI)) =
        Pi.single k 1 := by
      ext m; simp only [tensorVecEquiv_tmul, LinearEquiv.refl_apply, Pi.single_apply, one_smul]
      split_ifs <;> simp [map_one, map_zero]
    rw [h1A] at hjk
    simpa [u3Equiv, Matrix.mulVec, dotProduct, Pi.single_apply] using hjk
  have horth_mat : ∀ m' ∈ kPrimeMat, (u3Equiv AdeleQ).symm (blockDiag1 m') ∈ K := by
    intro m' hm'
    have hmem : (u2Equiv AdeleQ).symm m' ∈ kPrime := by
      change u2Equiv AdeleQ ((u2Equiv AdeleQ).symm m') ∈ kPrimeMat; simpa using hm'
    obtain ⟨g, hgK, hgO⟩ := horth _ hmem
    rwa [← horth_uniq m' g hgO]
  let _ : TopologicalSpace (UnitaryPoints (F := ℚ) formB AdeleQ) :=
    unitaryTopology (F := ℚ) formB AdeleQ
  let KM : Set (MatU3 AdeleQ) := u3Homeo AdeleQ '' (K : Set _)
  have hKM_comp : IsCompact KM := hgood.2.1.1.image (u3Homeo AdeleQ).continuous
  have hinf_cont : ∀ v : InfinitePlace ℚ, Continuous (infPlaceAlgHom v) := fun v =>
    (continuous_apply v).comp continuous_fst
  have hfin_cont : ∀ v : HeightOneSpectrum (𝓞 ℚ), Continuous (finPlaceAlgHom v) := fun v =>
    (RestrictedProduct.continuous_eval v).comp continuous_snd
  have hKinf_comp : ∀ v : InfinitePlace ℚ, IsCompact (Kinf v : Set (MatU3 v.Completion)) := by
    intro v
    let S : Set (MatU3 AdeleQ) :=
      (⋂ (w : InfinitePlace ℚ) (_ : w ≠ v),
        {m | MatU.mapHom eps3_sq (infPlaceAlgHom w).toRingHom m = 1}) ∩
      (⋂ w : HeightOneSpectrum (𝓞 ℚ),
        {m | MatU.mapHom eps3_sq (finPlaceAlgHom w).toRingHom m = 1})
    have hScl : IsClosed S :=
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (MatU.continuous_mapHom eps3_sq (hinf_cont w)) continuous_const).inter
      (isClosed_iInter fun w =>
        isClosed_eq (MatU.continuous_mapHom eps3_sq (hfin_cont w)) continuous_const)
    have himg : (Kinf v : Set (MatU3 v.Completion)) =
        MatU.mapHom eps3_sq (infPlaceAlgHom v).toRingHom '' (KM ∩ S) := by
      ext x; constructor
      · intro hx
        refine ⟨insertInfMat eps3_sq v x, ⟨⟨(u3Equiv AdeleQ).symm (insertInfMat eps3_sq v x), ?_,
          (u3Equiv AdeleQ).apply_symm_apply _⟩, ?_⟩, mapHom_insertInfMat_same eps3_sq v x⟩
        · rw [SetLike.mem_coe, hK_iff]; refine ⟨fun w => ?_, fun w => ?_⟩
          · by_cases hw : w = v
            · subst hw; rwa [mapHom_insertInfMat_same]
            · rw [mapHom_insertInfMat_ne eps3_sq v w hw]; exact (Kinf w).one_mem
          · rw [mapHom_insertInfMat_fin]; exact (Kfin w).one_mem
        · refine ⟨Set.mem_iInter.mpr fun w => Set.mem_iInter.mpr fun hw =>
            mapHom_insertInfMat_ne eps3_sq v w hw x,
            Set.mem_iInter.mpr fun w => mapHom_insertInfMat_fin eps3_sq v w x⟩
      · rintro ⟨m, ⟨⟨g, hg, rfl⟩, _⟩, rfl⟩
        have hgm : (u3Equiv AdeleQ).symm (u3Equiv AdeleQ g) ∈ K := by simpa using hg
        exact ((hK_iff _).mp hgm).1 v
    rw [himg]
    exact (hKM_comp.inter_right hScl).image (MatU.continuous_mapHom eps3_sq (hinf_cont v))
  have hKfin_comp : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      IsCompact (Kfin v : Set (MatU3 (v.adicCompletion ℚ))) := by
    intro v
    let S : Set (MatU3 AdeleQ) :=
      (⋂ w : InfinitePlace ℚ,
        {m | MatU.mapHom eps3_sq (infPlaceAlgHom w).toRingHom m = 1}) ∩
      (⋂ (w : HeightOneSpectrum (𝓞 ℚ)) (_ : w ≠ v),
        {m | MatU.mapHom eps3_sq (finPlaceAlgHom w).toRingHom m = 1})
    have hScl : IsClosed S :=
      (isClosed_iInter fun w =>
        isClosed_eq (MatU.continuous_mapHom eps3_sq (hinf_cont w)) continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (MatU.continuous_mapHom eps3_sq (hfin_cont w)) continuous_const)
    have himg : (Kfin v : Set (MatU3 (v.adicCompletion ℚ))) =
        MatU.mapHom eps3_sq (finPlaceAlgHom v).toRingHom '' (KM ∩ S) := by
      ext x; constructor
      · intro hx
        refine ⟨insertFinMat eps3_sq v x, ⟨⟨(u3Equiv AdeleQ).symm (insertFinMat eps3_sq v x), ?_,
          (u3Equiv AdeleQ).apply_symm_apply _⟩, ?_⟩, mapHom_insertFinMat_same eps3_sq v x⟩
        · rw [SetLike.mem_coe, hK_iff]; refine ⟨fun w => ?_, fun w => ?_⟩
          · rw [mapHom_insertFinMat_inf]; exact (Kinf w).one_mem
          · by_cases hw : w = v
            · subst hw; rwa [mapHom_insertFinMat_same]
            · rw [mapHom_insertFinMat_ne eps3_sq v w hw]; exact (Kfin w).one_mem
        · refine ⟨Set.mem_iInter.mpr fun w => mapHom_insertFinMat_inf eps3_sq v w x,
            Set.mem_iInter.mpr fun w => Set.mem_iInter.mpr fun hw =>
              mapHom_insertFinMat_ne eps3_sq v w hw x⟩
      · rintro ⟨m, ⟨⟨g, hg, rfl⟩, _⟩, rfl⟩
        have hgm : (u3Equiv AdeleQ).symm (u3Equiv AdeleQ g) ∈ K := by simpa using hg
        exact ((hK_iff _).mp hgm).2 v
    rw [himg]
    exact (hKM_comp.inter_right hScl).image (MatU.continuous_mapHom eps3_sq (hfin_cont v))
  -- Step 1: Archimedean place forces `c = 0`.
  let vInf : InfinitePlace ℚ := InfinitePlace.mk (Rat.castHom ℂ)
  have hm_inf : leviDiagHom hcd (-1 : (RI vInf.Completion)ˣ) ∈ Kinf vInf := by
    let φ : (RI vInf.Completion)ˣ →* stdLevi (F := ℚ) S Set.univ AdeleQ :=
      { toFun := fun u => ⟨(u3Equiv AdeleQ).symm (insertInfMat eps3_sq vInf (leviDiagHom hcd u)),
          insertInf_mem_stdLevi hcd hxB hyB hcB vInf u⟩
        map_one' := Subtype.ext (by
          change (u3Equiv AdeleQ).symm (insertInfMat eps3_sq vInf (leviDiagHom hcd 1)) = 1
          rw [MonoidHom.map_one, MonoidHom.map_one, MulEquiv.map_one])
        map_mul' := fun a b => Subtype.ext (by
          change (u3Equiv AdeleQ).symm (insertInfMat eps3_sq vInf (leviDiagHom hcd (a * b))) =
            (u3Equiv AdeleQ).symm (insertInfMat eps3_sq vInf (leviDiagHom hcd a)) *
              (u3Equiv AdeleQ).symm (insertInfMat eps3_sq vInf (leviDiagHom hcd b))
          rw [MonoidHom.map_mul, MonoidHom.map_mul, MulEquiv.map_mul]) }
    let C2 : Subgroup (RI vInf.Completion)ˣ :=
      { carrier := {1, -1}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
        inv_mem' := by rintro _ (rfl | rfl) <;> simp }
    have hcomp_pair : ∀ (X : Type) (τX : TopologicalSpace X) (S0 : Set X) (x1 x2 : X),
        S0 = {x1} ∪ {x2} → @IsCompact X τX S0 := by
      intro X τX S0 x1 x2 h; subst h
      exact @IsCompact.union X τX {x1} {x2}
        (@isCompact_singleton X τX x1) (@isCompact_singleton X τX x2)
    let τM0 : TopologicalSpace (stdLevi (F := ℚ) S Set.univ AdeleQ) :=
      @TopologicalSpace.induced _ _ Subtype.val (unitaryTopology (F := ℚ) formB AdeleQ)
    have hcompC : @IsCompact _ τM0 (C2.map φ : Set (stdLevi (F := ℚ) S Set.univ AdeleQ)) := by
      refine hcomp_pair _ τM0 _ (φ 1) (φ (-1)) (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro ⟨u, hu, rfl⟩
        rcases hu with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨-1, Or.inr rfl, rfl⟩
    have hKmem := abelian_levi_absorb hgood (C2.map φ) hcompC (φ (-1)) ⟨-1, Or.inr rfl, rfl⟩
    exact ((hK_iff _).mp hKmem).1 vInf |> fun h => by rwa [mapHom_insertInfMat_same] at h
  have hs_inf : blockDiag1 (matU2NegOne vInf.Completion) ∈ Kinf vInf := by
    have hins : insertInfMat eps2_sq vInf (matU2NegOne vInf.Completion) ∈ kPrimeMat := fun w => by
      rw [mapHom_insertInfMat_fin]; exact (kPrimeFinMat w).one_mem
    have hKmem := horth_mat _ hins
    rw [← insertInfMat_blockDiag1] at hKmem
    have := ((hK_iff _).mp hKmem).1 vInf
    rwa [mapHom_insertInfMat_same] at this
  have hc0 : c = 0 := archimedean_forces_c_zero hcd vInf (Kinf vInf) (hKinf_comp vInf) hm_inf hs_inf
  subst hc0
  -- Step 2: Split place `p = 5` yields `‖(1/5 : Q_5)‖ ≤ 1`, contradiction.
  let e5 := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨5, Nat.prime_five⟩).symm
  let iso3 : MatU3 (place5.adicCompletion ℚ) ≃* MatU3 ℚ_[5] :=
    { toFun := MatU.mapHom eps3_sq e5.toRingHom
      invFun := MatU.mapHom eps3_sq e5.symm.toRingHom
      left_inv := fun g => Subtype.ext (by
        ext j k; exact RI.ext (e5.symm_apply_apply (g.1 j k).re) (e5.symm_apply_apply (g.1 j k).im))
      right_inv := fun g => Subtype.ext (by
        ext j k; exact RI.ext (e5.apply_symm_apply (g.1 j k).re) (e5.apply_symm_apply (g.1 j k).im))
      map_mul' := map_mul _ }
  let K5 : Subgroup (MatU3 ℚ_[5]) := (Kfin place5).map iso3.toMonoidHom
  have hK5_comp : IsCompact (K5 : Set (MatU3 ℚ_[5])) :=
    (hKfin_comp place5).image (MatU.continuous_mapHom eps3_sq e5.continuous)
  have hK5_orth : ∀ g' ∈ k5Prime, blockDiag1 g' ∈ K5 := by
    intro g' hg'
    let g'v : MatU2 (place5.adicCompletion ℚ) := (matU2RingHomeo e5).symm g'
    have hg'v : g'v ∈ kPrimeFinMat place5 := by
      rw [kPrimeFinMat_place5]; change matU2RingHomeo e5 g'v ∈ k5Prime; simpa [g'v] using hg'
    have hins : insertFinMat eps2_sq place5 g'v ∈ kPrimeMat := fun w => by
      by_cases hw : w = place5
      · subst hw; rwa [mapHom_insertFinMat_same]
      · rw [mapHom_insertFinMat_ne eps2_sq place5 w hw]; exact (kPrimeFinMat w).one_mem
    have hKmem := horth_mat _ hins
    rw [← insertFinMat_blockDiag1] at hKmem
    have hfv : blockDiag1 g'v ∈ Kfin place5 := by
      have := ((hK_iff _).mp hKmem).2 place5
      rwa [mapHom_insertFinMat_same] at this
    refine ⟨blockDiag1 g'v, hfv, ?_⟩
    have hg'eq : MatU.mapHom eps2_sq e5.toRingHom g'v = g' :=
      (matU2RingHomeo e5).apply_symm_apply g'
    rw [← hg'eq]
    apply Subtype.ext; ext j k
    change (MatU.mapHom eps3_sq e5.toRingHom (blockDiag1 g'v)).1 j k =
      (blockDiag1 (MatU.mapHom eps2_sq e5.toRingHom g'v)).1 j k
    rw [MatU.mapHom_val, blockDiag1_val, blockDiag1_val, Matrix.map_apply]
    fin_cases j <;> fin_cases k <;> (simp [blockDiag1Raw, map_one, map_zero]; try rfl)
  have hK5_fin : ∀ u : (RI (place5.adicCompletion ℚ))ˣ,
      (u3Equiv AdeleQ).symm (insertFinMat eps3_sq place5 (leviDiagHom hcd u)) ∈ K →
        leviDiagHom hcd u ∈ Kfin place5 := fun u hKmem => by
    have h := ((hK_iff _).mp hKmem).2 place5
    rwa [mapHom_insertFinMat_same] at h
  exact padic5_contradiction hcd K5 hK5_comp hK5_orth
    (padic5_levi_mem hgood hcd hxB hyB hcB place5 (Kfin place5) hK5_fin e5)

end Mo390834Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390834.main) :=
  Mo390834Proof.refute_main
