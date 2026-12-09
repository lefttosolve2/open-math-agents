import OMAStatements.S_mo_371296
import Mathlib

open CategoryTheory AlgebraicGeometry Limits HomogeneousLocalization
open scoped DirectSum TensorProduct Polynomial Classical

noncomputable section

namespace Mo371296Proof

/-- Base ring `R0 = ℚ[t]`. -/
abbrev R0 : Type := Polynomial ℚ

/-- Two-variable polynomial ring `R2 = ℚ[t][X, Z]` (`0 ↦ X`, `1 ↦ Z`). -/
abbrev R2 : Type := MvPolynomial (Fin 2) R0

def varT : R2 := MvPolynomial.C Polynomial.X
def varX : R2 := MvPolynomial.X 0
def varZ : R2 := MvPolynomial.X 1

/-- The cubic polynomial `p = -(X³ + t³ Z³)` in `ℚ[t][X, Z]`. -/
def cubicP : R2 := -(varX ^ 3 + varT ^ 3 * varZ ^ 3)

/-- The homogeneous coordinate ring `𝒜 = ℚ[t][X, Y, Z] / (X³ + Y³ + t³ Z³)`, realized as a
free rank-3 `ℚ[t][X, Z]`-module with basis `{1, Y, Y²}` and relation `Y³ = -(X³ + t³ Z³)`. -/
structure CubicRing : Type where
  c0 : R2
  c1 : R2
  c2 : R2

namespace CubicRing

lemma ext {a b : CubicRing} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

instance : Zero CubicRing := ⟨⟨0, 0, 0⟩⟩
instance : One CubicRing := ⟨⟨1, 0, 0⟩⟩
instance : Add CubicRing := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg CubicRing := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub CubicRing := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩

instance : Mul CubicRing :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 + cubicP * (a.c1 * b.c2 + a.c2 * b.c1),
     a.c0 * b.c1 + a.c1 * b.c0 + cubicP * (a.c2 * b.c2),
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩

instance : SMul ℕ CubicRing := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : SMul ℤ CubicRing := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : NatCast CubicRing := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast CubicRing := ⟨fun n => ⟨n, 0, 0⟩⟩

@[simp] lemma zero_c0 : (0 : CubicRing).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : CubicRing).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : CubicRing).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : CubicRing).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : CubicRing).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : CubicRing).c2 = 0 := rfl
@[simp] lemma add_c0 (a b : CubicRing) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : CubicRing) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : CubicRing) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma neg_c0 (a : CubicRing) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : CubicRing) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : CubicRing) : (-a).c2 = -a.c2 := rfl
@[simp] lemma sub_c0 (a b : CubicRing) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : CubicRing) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : CubicRing) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma mul_c0 (a b : CubicRing) :
    (a * b).c0 = a.c0 * b.c0 + cubicP * (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] lemma mul_c1 (a b : CubicRing) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + cubicP * (a.c2 * b.c2) := rfl
@[simp] lemma mul_c2 (a b : CubicRing) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma nsmul_c0 (n : ℕ) (a : CubicRing) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma nsmul_c1 (n : ℕ) (a : CubicRing) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma nsmul_c2 (n : ℕ) (a : CubicRing) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma zsmul_c0 (n : ℤ) (a : CubicRing) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma zsmul_c1 (n : ℤ) (a : CubicRing) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma zsmul_c2 (n : ℤ) (a : CubicRing) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : CubicRing).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : CubicRing).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : CubicRing).c2 = 0 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : (n : CubicRing).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : (n : CubicRing).c1 = 0 := rfl
@[simp] lemma intCast_c2 (n : ℤ) : (n : CubicRing).c2 = 0 := rfl

instance : CommRing CubicRing where
  add_assoc a b c := CubicRing.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := CubicRing.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := CubicRing.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := CubicRing.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := CubicRing.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := CubicRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n a := n • a
  nsmul_zero a := CubicRing.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := CubicRing.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' a := CubicRing.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := CubicRing.ext (by simp [add_smul]) (by simp [add_smul]) (by simp [add_smul])
  zsmul_neg' n a := CubicRing.ext (by simp [add_smul]; ring)
    (by simp [add_smul]; ring) (by simp [add_smul]; ring)
  mul_assoc a b c := CubicRing.ext (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul a := CubicRing.ext (by simp) (by simp) (by simp)
  mul_one a := CubicRing.ext (by simp) (by simp) (by simp)
  left_distrib a b c := CubicRing.ext (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib a b c := CubicRing.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul a := CubicRing.ext (by simp) (by simp) (by simp)
  mul_zero a := CubicRing.ext (by simp) (by simp) (by simp)
  mul_comm a b := CubicRing.ext (by simp; ring) (by simp; ring) (by simp; ring)
  natCast_zero := CubicRing.ext (by simp) rfl rfl
  natCast_succ n := CubicRing.ext (by simp) (by simp) (by simp)
  intCast_ofNat n := CubicRing.ext (by simp) rfl rfl
  intCast_negSucc n := CubicRing.ext (by simp [Int.negSucc_eq]) (by simp) (by simp)

def ofR2 : R2 →+* CubicRing where
  toFun r := ⟨r, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := CubicRing.ext (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' _ _ := CubicRing.ext rfl (by simp) (by simp)

def ofR0 : R0 →+* CubicRing := ofR2.comp MvPolynomial.C

def X : CubicRing := ⟨varX, 0, 0⟩
def Y : CubicRing := ⟨0, 1, 0⟩
def Z : CubicRing := ⟨varZ, 0, 0⟩
def T : CubicRing := ofR0 Polynomial.X

lemma cubic_rel : X ^ 3 + Y ^ 3 + T ^ 3 * Z ^ 3 = 0 := by
  apply CubicRing.ext <;>
    simp [X, Y, Z, T, ofR0, ofR2, cubicP, varX, varZ, varT, pow_succ]

lemma Y_cube : Y ^ 3 = -(X ^ 3 + T ^ 3 * Z ^ 3) := by
  have h := cubic_rel
  linear_combination h

lemma eq_decomp (a : CubicRing) : a = ofR2 a.c0 + ofR2 a.c1 * Y + ofR2 a.c2 * Y ^ 2 :=
  CubicRing.ext (by simp [ofR2, Y, pow_two]) (by simp [ofR2, Y, pow_two])
    (by simp [ofR2, Y, pow_two])

/-! ### Grading `𝒜` on `CubicRing` -/

lemma cubicP_homog : cubicP.IsHomogeneous 3 := by
  unfold cubicP varX varZ varT
  have hX : (MvPolynomial.X (0 : Fin 2) : R2).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hZ : (MvPolynomial.X (1 : Fin 2) : R2).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hT : (MvPolynomial.C (Polynomial.X : R0) : R2).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h1 : ((MvPolynomial.X (0 : Fin 2) : R2) ^ 3).IsHomogeneous 3 := by
    simpa using hX.pow 3
  have h2 : ((MvPolynomial.C (Polynomial.X : R0) : R2) ^ 3 *
      (MvPolynomial.X (1 : Fin 2) : R2) ^ 3).IsHomogeneous 3 := by
    simpa using (hT.pow 3).mul (hZ.pow 3)
  exact (h1.add h2).neg

def AGrading (n : ℕ) : AddSubgroup CubicRing where
  carrier := {a | a.c0.IsHomogeneous n ∧
    (if n = 0 then a.c1 = 0 else a.c1.IsHomogeneous (n - 1)) ∧
    (if n ≤ 1 then a.c2 = 0 else a.c2.IsHomogeneous (n - 2))}
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩ <;> split_ifs <;>
      simp [MvPolynomial.isHomogeneous_zero]
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.add hb.1, ?_, ?_⟩
    · split_ifs with h
      · simp only [h, ↓reduceIte] at ha hb
        simp [ha.2.1, hb.2.1]
      · simp only [h, ↓reduceIte] at ha hb
        exact ha.2.1.add hb.2.1
    · split_ifs with h
      · simp only [h, ↓reduceIte] at ha hb
        simp [ha.2.2, hb.2.2]
      · simp only [h, ↓reduceIte] at ha hb
        exact ha.2.2.add hb.2.2
  neg_mem' := by
    intro a ha
    refine ⟨ha.1.neg, ?_, ?_⟩
    · split_ifs with h
      · simp only [h, ↓reduceIte] at ha
        simp [ha.2.1]
      · simp only [h, ↓reduceIte] at ha
        exact ha.2.1.neg
    · split_ifs with h
      · simp only [h, ↓reduceIte] at ha
        simp [ha.2.2]
      · simp only [h, ↓reduceIte] at ha
        exact ha.2.2.neg

lemma mem_AGrading_iff (n : ℕ) (a : CubicRing) :
    a ∈ AGrading n ↔ a.c0.IsHomogeneous n ∧
      (if n = 0 then a.c1 = 0 else a.c1.IsHomogeneous (n - 1)) ∧
      (if n ≤ 1 then a.c2 = 0 else a.c2.IsHomogeneous (n - 2)) := Iff.rfl

private lemma hom_mul_aux {r s : R2} {i j : ℕ} (hi : r.IsHomogeneous i) (hj : s.IsHomogeneous j)
    {k : ℕ} (hk : i + j = k) : (r * s).IsHomogeneous k := hk ▸ hi.mul hj

instance : SetLike.GradedMonoid AGrading where
  one_mem := by
    refine ⟨MvPolynomial.isHomogeneous_one _ _, ?_, ?_⟩ <;> simp
  mul_mem := by
    intro i j a b ha hb
    rw [mem_AGrading_iff] at ha hb ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h00 : (a.c0 * b.c0).IsHomogeneous (i + j) := ha.1.mul hb.1
      have h12 : (cubicP * (a.c1 * b.c2)).IsHomogeneous (i + j) := by
        by_cases hi : i = 0
        · simp [hi] at ha; simp [ha.2.1, MvPolynomial.isHomogeneous_zero]
        · by_cases hj : j ≤ 1
          · simp [hj] at hb; simp [hb.2.2, MvPolynomial.isHomogeneous_zero]
          · simp only [hi, ↓reduceIte] at ha; simp only [hj, ↓reduceIte] at hb
            exact hom_mul_aux cubicP_homog (ha.2.1.mul hb.2.2) (by omega)
      have h21 : (cubicP * (a.c2 * b.c1)).IsHomogeneous (i + j) := by
        by_cases hi : i ≤ 1
        · simp [hi] at ha; simp [ha.2.2, MvPolynomial.isHomogeneous_zero]
        · by_cases hj : j = 0
          · simp [hj] at hb; simp [hb.2.1, MvPolynomial.isHomogeneous_zero]
          · simp only [hi, ↓reduceIte] at ha; simp only [hj, ↓reduceIte] at hb
            exact hom_mul_aux cubicP_homog (ha.2.2.mul hb.2.1) (by omega)
      simpa [mul_add] using h00.add (h12.add h21)
    · split_ifs with hij
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        simp [hi, hj] at ha hb
        simp [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
      · have h01 : (a.c0 * b.c1).IsHomogeneous (i + j - 1) := by
          by_cases hj : j = 0
          · simp [hj] at hb; simp [hb.2.1, MvPolynomial.isHomogeneous_zero]
          · simp only [hj, ↓reduceIte] at hb
            exact hom_mul_aux ha.1 hb.2.1 (by omega)
        have h10 : (a.c1 * b.c0).IsHomogeneous (i + j - 1) := by
          by_cases hi : i = 0
          · simp [hi] at ha; simp [ha.2.1, MvPolynomial.isHomogeneous_zero]
          · simp only [hi, ↓reduceIte] at ha
            exact hom_mul_aux ha.2.1 hb.1 (by omega)
        have h22 : (cubicP * (a.c2 * b.c2)).IsHomogeneous (i + j - 1) := by
          by_cases hi : i ≤ 1
          · simp [hi] at ha; simp [ha.2.2, MvPolynomial.isHomogeneous_zero]
          · by_cases hj : j ≤ 1
            · simp [hj] at hb; simp [hb.2.2, MvPolynomial.isHomogeneous_zero]
            · simp only [hi, ↓reduceIte] at ha; simp only [hj, ↓reduceIte] at hb
              exact hom_mul_aux cubicP_homog (ha.2.2.mul hb.2.2) (by omega)
        exact (h01.add h10).add h22
    · split_ifs with hij
      · have h02 : a.c0 * b.c2 = 0 := by
          have hj : j ≤ 1 := by omega
          simp [hj] at hb; simp [hb.2.2]
        have h20 : a.c2 * b.c0 = 0 := by
          have hi : i ≤ 1 := by omega
          simp [hi] at ha; simp [ha.2.2]
        have h11 : a.c1 * b.c1 = 0 := by
          by_cases hi : i = 0
          · simp [hi] at ha; simp [ha.2.1]
          · have hj : j = 0 := by omega
            simp [hj] at hb; simp [hb.2.1]
        simp [h02, h20, h11]
      · have h02 : (a.c0 * b.c2).IsHomogeneous (i + j - 2) := by
          by_cases hj : j ≤ 1
          · simp [hj] at hb; simp [hb.2.2, MvPolynomial.isHomogeneous_zero]
          · simp only [hj, ↓reduceIte] at hb
            exact hom_mul_aux ha.1 hb.2.2 (by omega)
        have h11 : (a.c1 * b.c1).IsHomogeneous (i + j - 2) := by
          by_cases hi : i = 0
          · simp [hi] at ha; simp [ha.2.1, MvPolynomial.isHomogeneous_zero]
          · by_cases hj : j = 0
            · simp [hj] at hb; simp [hb.2.1, MvPolynomial.isHomogeneous_zero]
            · simp only [hi, ↓reduceIte] at ha; simp only [hj, ↓reduceIte] at hb
              exact hom_mul_aux ha.2.1 hb.2.1 (by omega)
        have h20 : (a.c2 * b.c0).IsHomogeneous (i + j - 2) := by
          by_cases hi : i ≤ 1
          · simp [hi] at ha; simp [ha.2.2, MvPolynomial.isHomogeneous_zero]
          · simp only [hi, ↓reduceIte] at ha
            exact hom_mul_aux ha.2.2 hb.1 (by omega)
        exact (h02.add h11).add h20

/-- Degree-`n` homogeneous component of `a : CubicRing`. -/
def homComp (n : ℕ) (a : CubicRing) : CubicRing :=
  ⟨MvPolynomial.homogeneousComponent n a.c0,
   if n = 0 then 0 else MvPolynomial.homogeneousComponent (n - 1) a.c1,
   if n ≤ 1 then 0 else MvPolynomial.homogeneousComponent (n - 2) a.c2⟩

lemma homComp_mem (n : ℕ) (a : CubicRing) : homComp n a ∈ AGrading n := by
  rw [mem_AGrading_iff]
  refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous n a.c0, ?_, ?_⟩
  · split_ifs with h
    · simp [homComp, h]
    · simp only [homComp, h, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous (n - 1) a.c1
  · split_ifs with h
    · simp [homComp, h]
    · simp only [homComp, h, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous (n - 2) a.c2

lemma homComp_eq_zero_of_gt (a : CubicRing) (n : ℕ)
    (hn : max a.c0.totalDegree (max (a.c1.totalDegree + 1) (a.c2.totalDegree + 2)) < n) :
    homComp n a = 0 := by
  apply CubicRing.ext
  · exact MvPolynomial.homogeneousComponent_eq_zero (n := n) (φ := a.c0) (by omega)
  · simp only [homComp, zero_c1]
    split_ifs with h
    · rfl
    · exact MvPolynomial.homogeneousComponent_eq_zero (n := n - 1) (φ := a.c1) (by omega)
  · simp only [homComp, zero_c2]
    split_ifs with h
    · rfl
    · exact MvPolynomial.homogeneousComponent_eq_zero (n := n - 2) (φ := a.c2) (by omega)

lemma homComp_of_mem {n m : ℕ} {a : CubicRing} (ha : a ∈ AGrading m) :
    homComp n a = if n = m then a else 0 := by
  rw [mem_AGrading_iff] at ha
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    apply CubicRing.ext
    · exact MvPolynomial.homogeneousComponent_eq_self ha.1
    · simp only [homComp]
      split_ifs with h
      · simp [h] at ha; exact ha.2.1.symm
      · simp only [h, ↓reduceIte] at ha; exact MvPolynomial.homogeneousComponent_eq_self ha.2.1
    · simp only [homComp]
      split_ifs with h
      · simp [h] at ha; exact ha.2.2.symm
      · simp only [h, ↓reduceIte] at ha; exact MvPolynomial.homogeneousComponent_eq_self ha.2.2
  · simp only [hnm, ↓reduceIte]
    apply CubicRing.ext
    · rw [homComp, MvPolynomial.homogeneousComponent_of_mem ha.1, if_neg hnm]; rfl
    · simp only [homComp, zero_c1]
      split_ifs with hn
      · rfl
      · by_cases hm : m = 0
        · simp [hm] at ha; simp [ha.2.1]
        · simp only [hm, ↓reduceIte] at ha
          rw [MvPolynomial.homogeneousComponent_of_mem ha.2.1, if_neg (by omega)]
    · simp only [homComp, zero_c2]
      split_ifs with hn
      · rfl
      · by_cases hm : m ≤ 1
        · simp [hm] at ha; simp [ha.2.2]
        · simp only [hm, ↓reduceIte] at ha
          rw [MvPolynomial.homogeneousComponent_of_mem ha.2.2, if_neg (by omega)]

lemma sum_c0 {ι : Type*} (s : Finset ι) (f : ι → CubicRing) :
    (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_c0, ih]

lemma sum_c1 {ι : Type*} (s : Finset ι) (f : ι → CubicRing) :
    (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_c1, ih]

lemma sum_c2 {ι : Type*} (s : Finset ι) (f : ι → CubicRing) :
    (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_c2, ih]

lemma sum_homComp (a : CubicRing) :
    ∑ n ∈ Finset.range (max a.c0.totalDegree
      (max (a.c1.totalDegree + 1) (a.c2.totalDegree + 2)) + 1), homComp n a = a := by
  set N := max a.c0.totalDegree (max (a.c1.totalDegree + 1) (a.c2.totalDegree + 2)) with hN_def
  have hN0 : a.c0.totalDegree ≤ N := le_max_left _ _
  have hN1 : a.c1.totalDegree + 1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : a.c2.totalDegree + 2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  apply CubicRing.ext
  · rw [sum_c0]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent a.c0]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero (n := k) (φ := a.c0) (by
      simp only [Finset.mem_range, not_lt] at hk; omega)
  · rw [sum_c1, Finset.sum_range_succ']
    simp only [homComp, ↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent a.c1]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero (n := k) (φ := a.c1) (by
      simp only [Finset.mem_range, not_lt] at hk; omega)
  · rw [sum_c2]
    obtain ⟨M, hM⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [homComp, show (0 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ 1 by omega, ↓reduceIte, add_zero]
    have hshift : ∀ k : ℕ, (if k + 1 + 1 ≤ 1 then (0 : R2)
        else MvPolynomial.homogeneousComponent (k + 1 + 1 - 2) a.c2) =
        MvPolynomial.homogeneousComponent k a.c2 := fun k => by
      have : ¬(k + 1 + 1 ≤ 1) := by omega
      simp [this]
    simp_rw [hshift]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent a.c2]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero (n := k) (φ := a.c2) (by
      simp only [Finset.mem_range, not_lt] at hk; omega)

def decomposeAux (a : CubicRing) : ⨁ n : ℕ, AGrading n :=
  ∑ n ∈ Finset.range (max a.c0.totalDegree
    (max (a.c1.totalDegree + 1) (a.c2.totalDegree + 2)) + 1),
    DirectSum.of (fun n => AGrading n) n ⟨homComp n a, homComp_mem n a⟩

lemma finset_sum_subtype_val {M : Type*} [AddCommGroup M] {S : AddSubgroup M}
    {ι : Type*} (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : M) = ∑ i ∈ s, (f i : M) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, AddSubgroup.coe_add, ih]

lemma decomposeAux_apply (a : CubicRing) (n : ℕ) :
    ((decomposeAux a n : AGrading n) : CubicRing) = homComp n a := by
  unfold decomposeAux
  rw [DirectSum.sum_apply, finset_sum_subtype_val]
  by_cases hn : n ∈ Finset.range (max a.c0.totalDegree
      (max (a.c1.totalDegree + 1) (a.c2.totalDegree + 2)) + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have h0 : DirectSum.of (fun n => ↥(AGrading n)) k ⟨homComp k a, homComp_mem k a⟩ n = 0 :=
        DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)
      rw [h0]; rfl
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_range, not_lt] at hn
      exact (homComp_eq_zero_of_gt a n (by omega)).symm
    · intro k hk
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      have h0 : DirectSum.of (fun n => ↥(AGrading n)) k ⟨homComp k a, homComp_mem k a⟩ n = 0 :=
        DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)
      rw [h0]; rfl

instance : DirectSum.Decomposition AGrading where
  decompose' := decomposeAux
  left_inv a := by
    unfold decomposeAux
    rw [map_sum]
    simpa using sum_homComp a
  right_inv x := by
    ext n
    rw [decomposeAux_apply]
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
      exact CubicRing.ext (by simp [homComp]) (by simp [homComp]) (by simp [homComp])
    | of m y =>
      simp only [DirectSum.coeAddMonoidHom_of, homComp_of_mem y.2]
      by_cases hnm : n = m
      · subst hnm; simp
      · have h0 : DirectSum.of (fun i => ↥(AGrading i)) m y n = 0 :=
          DFinsupp.single_eq_of_ne hnm
        rw [if_neg hnm, h0]; rfl
    | add x y ihx ihy =>
      have hadd : homComp n (DirectSum.coeAddMonoidHom AGrading x +
          DirectSum.coeAddMonoidHom AGrading y) =
          homComp n (DirectSum.coeAddMonoidHom AGrading x) +
          homComp n (DirectSum.coeAddMonoidHom AGrading y) :=
        CubicRing.ext (by simp [homComp, map_add])
          (by simp only [homComp, add_c1]; split_ifs <;> simp [map_add])
          (by simp only [homComp, add_c2]; split_ifs <;> simp [map_add])
      rw [map_add, hadd, ihx, ihy]
      simp

instance : GradedRing AGrading where

/-! ### `AGrading 0 ≃+* ℚ[t]` and `FiniteType` -/

lemma mem_AGrading_zero_iff (a : CubicRing) :
    a ∈ AGrading 0 ↔ ∃ r : R0, a = ofR0 r := by
  rw [mem_AGrading_iff]
  constructor
  · rintro ⟨hc0, hc1, hc2⟩
    simp only [↓reduceIte, zero_le] at hc1 hc2
    have h0 : a.c0 = MvPolynomial.C (MvPolynomial.coeff 0 a.c0) := by
      rw [← MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_eq_self hc0]
    refine ⟨MvPolynomial.coeff 0 a.c0, ?_⟩
    exact CubicRing.ext h0 hc1 hc2
  · rintro ⟨r, rfl⟩
    refine ⟨MvPolynomial.isHomogeneous_C _ r, by simp [ofR0, ofR2], by simp [ofR0, ofR2]⟩

def AZeroHom : AGrading 0 →+* R0 where
  toFun a := MvPolynomial.constantCoeff (a : CubicRing).c0
  map_one' := by simp
  map_mul' a b := by
    rcases (mem_AGrading_zero_iff a).mp a.2 with ⟨r, hr⟩
    rcases (mem_AGrading_zero_iff b).mp b.2 with ⟨s, hs⟩
    have hmul : ((a * b : AGrading 0) : CubicRing) = ofR0 (r * s) := by
      change (a : CubicRing) * (b : CubicRing) = _
      rw [hr, hs, map_mul]
    rw [hmul, hr, hs]
    simp [ofR0, ofR2]
  map_zero' := by simp
  map_add' a b := by simp

def AZeroEquiv : AGrading 0 ≃+* R0 :=
  RingEquiv.ofBijective AZeroHom
    ⟨by
      intro a b hab
      rcases (mem_AGrading_zero_iff a).mp a.2 with ⟨r, hr⟩
      rcases (mem_AGrading_zero_iff b).mp b.2 with ⟨s, hs⟩
      have hrs : r = s := by
        simpa [AZeroHom, hr, hs, ofR0, ofR2] using hab
      apply Subtype.ext; rw [hr, hs, hrs],
     by
      intro r
      exact ⟨⟨ofR0 r, (mem_AGrading_zero_iff _).mpr ⟨r, rfl⟩⟩, by simp [AZeroHom, ofR0, ofR2]⟩⟩

lemma X_mem : X ∈ AGrading 1 := by
  rw [mem_AGrading_iff]
  exact ⟨MvPolynomial.isHomogeneous_X _ 0, by simp [CubicRing.X, MvPolynomial.isHomogeneous_zero],
    by simp [CubicRing.X]⟩

lemma Y_mem : Y ∈ AGrading 1 := by
  rw [mem_AGrading_iff]
  exact ⟨MvPolynomial.isHomogeneous_zero _ _ 1, by simp [Y, MvPolynomial.isHomogeneous_one],
    by simp [Y]⟩

lemma Z_mem : Z ∈ AGrading 1 := by
  rw [mem_AGrading_iff]
  exact ⟨MvPolynomial.isHomogeneous_X _ 1, by simp [Z, MvPolynomial.isHomogeneous_zero],
    by simp [Z]⟩

lemma T_mem : T ∈ AGrading 0 := (mem_AGrading_zero_iff T).mpr ⟨Polynomial.X, rfl⟩

lemma adjoin_XYZ_eq_top : Algebra.adjoin (AGrading 0) ({X, Y, Z} : Set CubicRing) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [eq_decomp a]
  have hR2 : ∀ r : R2, ofR2 r ∈ Algebra.adjoin (AGrading 0) ({X, Y, Z} : Set CubicRing) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have : ofR2 (MvPolynomial.C c) = algebraMap (AGrading 0) CubicRing
          ⟨ofR0 c, (mem_AGrading_zero_iff _).mpr ⟨c, rfl⟩⟩ := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact Algebra.subset_adjoin (by simp [X, ofR2, varX])
      · exact Algebra.subset_adjoin (by simp [Z, ofR2, varZ])
  have hY : Y ∈ Algebra.adjoin (AGrading 0) ({X, Y, Z} : Set CubicRing) :=
    Algebra.subset_adjoin (by simp)
  exact add_mem (add_mem (hR2 a.c0) (mul_mem (hR2 a.c1) hY))
    (mul_mem (hR2 a.c2) (pow_mem hY 2))

instance : Algebra.FiniteType (AGrading 0) CubicRing :=
  ⟨⟨{X, Y, Z}, by simpa using adjoin_XYZ_eq_top⟩⟩

/-! ### `IsDomain CubicRing` via embedding into `K(X)[Y] / (Y³ + X³ + (tZ)³)` -/

section Domain

abbrev KBase : Type := FractionRing (Polynomial R0)
abbrev KX : Type := RatFunc KBase

private def r0ToK : R0 →+* KBase :=
  (algebraMap (Polynomial R0) KBase).comp Polynomial.C

private def r2ToPolyK : R2 →+* Polynomial KBase :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp r0ToK)
    (fun i => if i = 0 then Polynomial.X
      else Polynomial.C (algebraMap (Polynomial R0) KBase Polynomial.X))

private def r2ToKX : R2 →+* KX :=
  (algebraMap (Polynomial KBase) KX).comp r2ToPolyK

private lemma r2ToPolyK_injective : Function.Injective r2ToPolyK := by
  intro p q hpq
  apply MvPolynomial.ext
  intro m
  have hX := congrArg (fun f : Polynomial KBase => f.coeff (m 0)) hpq
  have hformula : ∀ (r : R2) (k : ℕ),
      (r2ToPolyK r).coeff k =
        algebraMap (Polynomial R0) KBase
          (∑ d ∈ r.support.filter (fun s : Fin 2 →₀ ℕ => s 0 = k),
            Polynomial.C (MvPolynomial.coeff d r) * Polynomial.X ^ (d 1)) := by
    intro r k
    induction r using MvPolynomial.induction_on' with
    | monomial s c =>
      simp only [r2ToPolyK, MvPolynomial.eval₂Hom_monomial, Finsupp.prod, RingHom.comp_apply]
      have hprod : (∏ x ∈ s.support,
          (if x = (0 : Fin 2) then (Polynomial.X : Polynomial KBase)
            else Polynomial.C (algebraMap (Polynomial R0) KBase Polynomial.X)) ^ s x) =
          Polynomial.C (algebraMap (Polynomial R0) KBase (Polynomial.X ^ s 1)) *
          Polynomial.X ^ s 0 := by
        have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
        rw [Finset.prod_subset hsub (fun x _ hx => by
          simp [Finsupp.notMem_support_iff.mp hx])]
        simp [mul_comm, map_pow]
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hc : c = 0
      · subst hc; simp [r0ToK]
      · rw [MvPolynomial.support_monomial, if_neg hc]
        by_cases hk : k = s 0
        · subst hk
          simp [r0ToK, Finset.filter_singleton, map_mul, map_pow]
        · have hne : s 0 ≠ k := Ne.symm hk
          simp [hk, hne, Finset.filter_singleton]
    | add f g ihf ihg =>
      rw [map_add, Polynomial.coeff_add, ihf, ihg, ← map_add]
      congr 1
      have hsub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
      have h1 : ∀ (h : R2) (S : Finset (Fin 2 →₀ ℕ)), h.support ⊆ S →
          ∑ d ∈ h.support.filter (fun s : Fin 2 →₀ ℕ => s 0 = k),
            Polynomial.C (MvPolynomial.coeff d h) * Polynomial.X ^ (d 1) =
          ∑ d ∈ S.filter (fun s : Fin 2 →₀ ℕ => s 0 = k),
            Polynomial.C (MvPolynomial.coeff d h) * Polynomial.X ^ (d 1) := by
        intro h S hS
        refine Finset.sum_subset (Finset.filter_subset_filter _ hS) fun d hd hd' => ?_
        have : MvPolynomial.coeff d h = 0 := by
          by_contra hne; exact hd' (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne,
            (Finset.mem_filter.mp hd).2⟩)
        simp [this]
      rw [h1 (f + g) (f.support ∪ g.support) hsub,
          h1 f (f.support ∪ g.support) Finset.subset_union_left,
          h1 g (f.support ∪ g.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [map_add, add_mul]
  rw [hformula p (m 0), hformula q (m 0)] at hX
  have hinj := IsFractionRing.injective (Polynomial R0) KBase hX
  have hZ := congrArg (fun f : Polynomial R0 => f.coeff (m 1)) hinj
  have hcoeffZ : ∀ (r : R2),
      (∑ d ∈ r.support.filter (fun s : Fin 2 →₀ ℕ => s 0 = m 0),
        Polynomial.C (MvPolynomial.coeff d r) * Polynomial.X ^ (d 1)).coeff (m 1) =
      MvPolynomial.coeff m r := by
    intro r
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d hd hdm
        rw [if_neg]
        intro h1
        apply hdm; ext i; fin_cases i
        · exact (Finset.mem_filter.mp hd).2
        · exact h1.symm
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, (rfl : m 0 = m 0)⟩) h
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro d hd
        rw [if_neg]
        intro h1
        apply hm
        have : d = m := by
          ext i; fin_cases i
          · exact (Finset.mem_filter.mp hd).2
          · exact h1.symm
        exact this ▸ (Finset.mem_filter.mp hd).1
  rw [hcoeffZ p, hcoeffZ q] at hZ
  exact hZ

private lemma r2ToKX_injective : Function.Injective r2ToKX :=
  (IsFractionRing.injective (Polynomial KBase) KX).comp r2ToPolyK_injective

private def tZ_K : KBase :=
  algebraMap (Polynomial R0) KBase (Polynomial.C Polynomial.X * Polynomial.X)

private lemma tZ_K_ne_zero : tZ_K ≠ 0 := by
  unfold tZ_K
  intro h
  have h0 := IsFractionRing.injective (Polynomial R0) KBase (h.trans (map_zero _).symm)
  have h1 := congrArg (fun f : Polynomial R0 => f.coeff 1) h0
  simp at h1

private lemma r2ToPolyK_cubicP :
    r2ToPolyK cubicP = -(Polynomial.X ^ 3 + Polynomial.C (tZ_K ^ 3)) := by
  simp [cubicP, varX, varZ, varT, r2ToPolyK, r0ToK, tZ_K, map_pow, mul_pow, map_mul]

private lemma rootMult_cube {a : Polynomial KBase} (ha : a ≠ 0) (r : KBase) :
    (a ^ 3).rootMultiplicity r = 3 * a.rootMultiplicity r := by
  have h2 : a * a ≠ 0 := mul_ne_zero ha ha
  have h3 : a * (a * a) ≠ 0 := mul_ne_zero ha h2
  rw [show a ^ 3 = a * (a * a) by ring, Polynomial.rootMultiplicity_mul h3,
      Polynomial.rootMultiplicity_mul h2]
  omega

private lemma cubicP_not_cube_KX :
    ∀ u : KX, u ^ 3 ≠ r2ToKX cubicP := by
  intro u hu
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial KBase) u
  have hb' : (b : Polynomial KBase) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have heq : algebraMap (Polynomial KBase) KX (a ^ 3) =
      algebraMap (Polynomial KBase) KX (r2ToPolyK cubicP * (b : Polynomial KBase) ^ 3) := by
    have hdiv : (algebraMap (Polynomial KBase) KX a /
        algebraMap (Polynomial KBase) KX b) ^ 3 =
        algebraMap (Polynomial KBase) KX (r2ToPolyK cubicP) := hu
    rw [div_pow, div_eq_iff (pow_ne_zero 3 (by
      intro h0; exact hb' (IsFractionRing.injective (Polynomial KBase) KX
        (h0.trans (map_zero _).symm))))] at hdiv
    simpa [map_pow, map_mul] using hdiv
  have hpoly : a ^ 3 = r2ToPolyK cubicP * (b : Polynomial KBase) ^ 3 :=
    IsFractionRing.injective (Polynomial KBase) KX heq
  have hcp0 : r2ToPolyK cubicP ≠ 0 := by
    rw [r2ToPolyK_cubicP]
    intro h0
    have h3 := congrArg (fun f : Polynomial KBase => f.coeff 3) h0
    simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte] at h3
    norm_num at h3
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero hcp0 (pow_ne_zero 3 hb') hpoly.symm
  have hm := congrArg (Polynomial.rootMultiplicity (-tZ_K)) hpoly
  rw [rootMult_cube ha0,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hcp0 (pow_ne_zero 3 hb')),
      rootMult_cube hb'] at hm
  have hfac : r2ToPolyK cubicP =
      (Polynomial.X - Polynomial.C (-tZ_K)) *
      (-(Polynomial.X ^ 2 - Polynomial.C tZ_K * Polynomial.X + Polynomial.C (tZ_K ^ 2))) := by
    rw [r2ToPolyK_cubicP]
    simp only [map_neg, sub_neg_eq_add, map_pow]
    ring
  set Q : Polynomial KBase :=
    -(Polynomial.X ^ 2 - Polynomial.C tZ_K * Polynomial.X + Polynomial.C (tZ_K ^ 2))
  have hQeval : Q.eval (-tZ_K) ≠ 0 := by
    simp only [Q, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have : -((-tZ_K) ^ 2 - tZ_K * (-tZ_K) + tZ_K ^ 2) = -(3 : KBase) * tZ_K ^ 2 := by ring
    rw [this]
    have h3 : (3 : KBase) ≠ 0 := by
      intro h
      have h' : (3 : KBase) = algebraMap ℚ KBase 3 := by simp
      rw [h'] at h
      have := (algebraMap ℚ KBase).injective (h.trans (map_zero _).symm)
      norm_num at this
    exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 tZ_K_ne_zero)
  have hQ0 : Q ≠ 0 := fun h => hQeval (by simp [h])
  have hrm1 : (r2ToPolyK cubicP).rootMultiplicity (-tZ_K) = 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hQ0),
        Polynomial.rootMultiplicity_X_sub_C_self,
        Polynomial.rootMultiplicity_eq_zero hQeval, add_zero]
  rw [hrm1] at hm
  omega

private def cubicPolyKX : Polynomial KX :=
  Polynomial.X ^ 3 - Polynomial.C (r2ToKX cubicP)

private lemma cubicPolyKX_irreducible : Irreducible cubicPolyKX := by
  have hdeg : cubicPolyKX.natDegree = 3 := by
    unfold cubicPolyKX
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  intro u hu
  rw [Polynomial.IsRoot, cubicPolyKX, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
  exact cubicP_not_cube_KX u hu

private def cubicToField :
    CubicRing →+* Polynomial KX ⧸ Ideal.span ({cubicPolyKX} : Set (Polynomial KX)) where
  toFun a := Ideal.Quotient.mk _
    (Polynomial.C (r2ToKX a.c0) + Polynomial.C (r2ToKX a.c1) * Polynomial.X +
      Polynomial.C (r2ToKX a.c2) * Polynomial.X ^ 2)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add]
    congr 1
    simp only [add_c0, add_c1, add_c2, map_add]
    ring
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(Polynomial.C (r2ToKX (a.c1 * b.c2 + a.c2 * b.c1)) +
        Polynomial.C (r2ToKX (a.c2 * b.c2)) * Polynomial.X), ?_⟩
    simp only [mul_c0, mul_c1, mul_c2, map_add, map_mul, cubicPolyKX]
    ring

private lemma cubicToField_injective : Function.Injective cubicToField := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [cubicToField, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  rcases ha with ⟨q, hq⟩
  have hdegP : cubicPolyKX.natDegree = 3 := by
    unfold cubicPolyKX
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hq0 : q = 0 := by
    by_contra hne
    have hdeg_lhs : (Polynomial.C (r2ToKX a.c0) + Polynomial.C (r2ToKX a.c1) * Polynomial.X +
        Polynomial.C (r2ToKX a.c2) * Polynomial.X ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg_rhs : (cubicPolyKX * q).natDegree ≥ 3 := by
      have hcp0 : cubicPolyKX ≠ 0 := by intro h; rw [h] at hdegP; norm_num at hdegP
      rw [Polynomial.natDegree_mul hcp0 hne, hdegP]; omega
    rw [hq] at hdeg_lhs; omega
  rw [hq0, mul_zero] at hq
  have hc0 : r2ToKX a.c0 = 0 := by
    have := congrArg (fun f : Polynomial KX => f.coeff 0) hq
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using this
  have hc1 : r2ToKX a.c1 = 0 := by
    have := congrArg (fun f : Polynomial KX => f.coeff 1) hq
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using this
  have hc2 : r2ToKX a.c2 = 0 := by
    have := congrArg (fun f : Polynomial KX => f.coeff 2) hq
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using this
  exact CubicRing.ext
    (r2ToKX_injective (hc0.trans (map_zero _).symm))
    (r2ToKX_injective (hc1.trans (map_zero _).symm))
    (r2ToKX_injective (hc2.trans (map_zero _).symm))

instance : IsDomain CubicRing := by
  have : (Ideal.span ({cubicPolyKX} : Set (Polynomial KX))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible cubicPolyKX_irreducible
  exact Function.Injective.isDomain cubicToField cubicToField_injective

end Domain

/-! ### The blowup graded subring `B ⊆ CubicRing` -/

def bGens : Set CubicRing :=
  {X ^ 2, X * Y, Y ^ 2, X * Z, Y * Z, T * Z ^ 2}

def BSubalg : Subalgebra (AGrading 0) CubicRing :=
  Algebra.adjoin (AGrading 0) bGens

def BSubring : Subring CubicRing := BSubalg.toSubring

abbrev BRing : Type := BSubring

instance : CommRing BRing := BSubring.toCommRing
instance : IsDomain BRing := BSubring.instIsDomainSubtypeMem
instance : AddGroup BRing := inferInstance

lemma bGens_mem_A2 : ∀ g ∈ bGens, g ∈ AGrading 2 := by
  intro g hg
  simp only [bGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [pow_two] using SetLike.mul_mem_graded X_mem X_mem
  · exact SetLike.mul_mem_graded X_mem Y_mem
  · simpa [pow_two] using SetLike.mul_mem_graded Y_mem Y_mem
  · exact SetLike.mul_mem_graded X_mem Z_mem
  · exact SetLike.mul_mem_graded Y_mem Z_mem
  · have hZ2 : Z ^ 2 ∈ AGrading 2 := by simpa [pow_two] using SetLike.mul_mem_graded Z_mem Z_mem
    simpa using SetLike.mul_mem_graded T_mem hZ2

lemma homComp_add (k : ℕ) (u v : CubicRing) : homComp k (u + v) = homComp k u + homComp k v :=
  CubicRing.ext (by simp [homComp, map_add])
    (by simp only [homComp, add_c1]; split_ifs <;> simp [map_add])
    (by simp only [homComp, add_c2]; split_ifs <;> simp [map_add])

lemma homComp_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → CubicRing) :
    homComp k (∑ x ∈ s, f x) = ∑ x ∈ s, homComp k (f x) := by
  induction s using Finset.cons_induction with
  | empty => exact CubicRing.ext (by simp [homComp]) (by simp [homComp]) (by simp [homComp])
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, homComp_add, ih]

lemma homComp_mul (k : ℕ) (u v : CubicRing) :
    homComp k (u * v) = ∑ i ∈ Finset.range (k + 1), homComp i u * homComp (k - i) v := by
  have hu_eq := (sum_homComp u).symm
  have hv_eq := (sum_homComp v).symm
  set Nu := max u.c0.totalDegree (max (u.c1.totalDegree + 1) (u.c2.totalDegree + 2))
  set Nv := max v.c0.totalDegree (max (v.c1.totalDegree + 1) (v.c2.totalDegree + 2))
  conv_lhs => rw [hu_eq, hv_eq, Finset.sum_mul]
  rw [homComp_sum]
  simp_rw [Finset.mul_sum, homComp_sum]
  have hterm : ∀ i j, homComp k (homComp i u * homComp j v) =
      if k = i + j then homComp i u * homComp j v else 0 := fun i j =>
    homComp_of_mem (SetLike.mul_mem_graded (homComp_mem i u) (homComp_mem j v))
  simp_rw [hterm]
  have hstep : ∀ i, (∑ j ∈ Finset.range (Nv + 1),
      if k = i + j then homComp i u * homComp j v else 0) =
      if i ≤ k then homComp i u * homComp (k - i) v else 0 := by
    intro i
    by_cases hik : i ≤ k
    · rw [if_pos hik]
      by_cases hj : k - i ∈ Finset.range (Nv + 1)
      · rw [Finset.sum_eq_single (k - i)]
        · rw [if_pos (by omega)]
        · intro j _ hjne; rw [if_neg]; omega
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · simp only [Finset.mem_range, not_lt] at hj
          rw [homComp_eq_zero_of_gt v (k - i) (by omega), mul_zero]
        · intro j hjm; rw [if_neg]
          simp only [Finset.mem_range] at hjm hj; omega
    · rw [if_neg hik, Finset.sum_eq_zero]
      intro j _; rw [if_neg]; omega
  simp_rw [hstep]
  have hle : ∀ i ∈ Finset.range (k + 1),
      (if i ≤ k then homComp i u * homComp (k - i) v else 0) =
        homComp i u * homComp (k - i) v := by
    intro i hi; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [← Finset.sum_congr rfl hle]
  symm
  let N := max k Nu
  have hA : (∑ i ∈ Finset.range (k + 1),
      if i ≤ k then homComp i u * homComp (k - i) v else 0) =
      ∑ i ∈ Finset.range (N + 1),
      if i ≤ k then homComp i u * homComp (k - i) v else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [if_neg]; simp only [Finset.mem_range, not_lt] at hi; omega
  have hB : (∑ i ∈ Finset.range (Nu + 1),
      if i ≤ k then homComp i u * homComp (k - i) v else 0) =
      ∑ i ∈ Finset.range (N + 1),
      if i ≤ k then homComp i u * homComp (k - i) v else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    split_ifs
    · simp only [Finset.mem_range, not_lt] at hi
      rw [homComp_eq_zero_of_gt u i (by omega), zero_mul]
    · rfl
  rw [hA, hB]

lemma homComp_mem_B_and_odd (x : CubicRing) (hx : x ∈ BSubalg) :
    (∀ k, homComp k x ∈ BSubalg) ∧ (∀ k, Odd k → homComp k x = 0) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro g hg
    have hg2 := bGens_mem_A2 g hg
    constructor
    · intro k; rw [homComp_of_mem hg2]; split_ifs
      · exact Algebra.subset_adjoin hg
      · exact zero_mem _
    · intro k hk; rw [homComp_of_mem hg2, if_neg]; rintro rfl; exact (by decide : ¬Odd 2) hk
  · intro c
    constructor
    · intro k
      change homComp k (c : CubicRing) ∈ BSubalg
      rw [homComp_of_mem c.2]; split_ifs
      · exact Subalgebra.algebraMap_mem _ c
      · exact zero_mem _
    · intro k hk
      change homComp k (c : CubicRing) = 0
      rw [homComp_of_mem c.2, if_neg]; rintro rfl; exact (by decide : ¬Odd 0) hk
  · intro u v _ _ ihu ihv
    exact ⟨fun k => by rw [homComp_add]; exact add_mem (ihu.1 k) (ihv.1 k),
           fun k hk => by rw [homComp_add, ihu.2 k hk, ihv.2 k hk, add_zero]⟩
  · intro u v _ _ ihu ihv
    constructor
    · intro k; rw [homComp_mul]
      exact sum_mem fun i _ => mul_mem (ihu.1 i) (ihv.1 (k - i))
    · intro k hk; rw [homComp_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.even_or_odd i with he | ho
      · have ho2 : Odd (k - i) := by
          rcases he with ⟨m, hm⟩; rcases hk with ⟨r, hr⟩
          exact ⟨r - m, by omega⟩
        rw [ihv.2 (k - i) ho2, mul_zero]
      · rw [ihu.2 i ho, zero_mul]

def BGrading (n : ℕ) : AddSubgroup BRing where
  carrier := {x : BRing | (x : CubicRing) ∈ AGrading (2 * n)}
  zero_mem' := show (0 : CubicRing) ∈ AGrading (2 * n) from zero_mem _
  add_mem' {a b} ha hb := show (a : CubicRing) + (b : CubicRing) ∈ AGrading (2 * n) from
    add_mem ha hb
  neg_mem' {a} ha := show -(a : CubicRing) ∈ AGrading (2 * n) from neg_mem ha

lemma mem_BGrading_iff (n : ℕ) (x : BRing) :
    x ∈ BGrading n ↔ (x : CubicRing) ∈ AGrading (2 * n) := Iff.rfl

instance : SetLike.GradedMonoid BGrading where
  one_mem := (mem_BGrading_iff 0 1).mpr (SetLike.one_mem_graded AGrading)
  mul_mem i j a b ha hb := by
    rw [mem_BGrading_iff] at ha hb ⊢
    rw [mul_add]
    exact SetLike.mul_mem_graded ha hb

def BDecomposeAux (x : BRing) : ⨁ n : ℕ, BGrading n :=
  ∑ n ∈ Finset.range (max (x : CubicRing).c0.totalDegree
    (max ((x : CubicRing).c1.totalDegree + 1) ((x : CubicRing).c2.totalDegree + 2)) + 1),
    DirectSum.of (fun n => BGrading n) n
      ⟨⟨homComp (2 * n) x, (homComp_mem_B_and_odd x x.2).1 (2 * n)⟩,
        (mem_BGrading_iff n _).mpr (homComp_mem (2 * n) x)⟩

lemma finset_sum_b_val {ι : Type*} (s : Finset ι) (f : ι → BRing) :
    ((∑ i ∈ s, f i : BRing) : CubicRing) = ∑ i ∈ s, (f i : CubicRing) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Subring.coe_add, ih]

lemma BDecomposeAux_apply (y : BRing) (n : ℕ) :
    (((BDecomposeAux y n : BGrading n) : BRing) : CubicRing) = homComp (2 * n) (y : CubicRing) := by
  unfold BDecomposeAux
  rw [DirectSum.sum_apply, finset_sum_subtype_val, finset_sum_b_val]
  set Ny := max (y : CubicRing).c0.totalDegree
    (max ((y : CubicRing).c1.totalDegree + 1) ((y : CubicRing).c2.totalDegree + 2))
  by_cases hn : n ∈ Finset.range (Ny + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have h0 : DirectSum.of (fun n => ↥(BGrading n)) k
          ⟨⟨homComp (2 * k) y, (homComp_mem_B_and_odd y y.2).1 (2 * k)⟩,
            (mem_BGrading_iff k _).mpr (homComp_mem (2 * k) y)⟩ n = 0 :=
        DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)
      rw [h0]; rfl
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_range, not_lt] at hn
      exact (homComp_eq_zero_of_gt y (2 * n) (by omega)).symm
    · intro k hk
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      have h0 : DirectSum.of (fun n => ↥(BGrading n)) k
          ⟨⟨homComp (2 * k) y, (homComp_mem_B_and_odd y y.2).1 (2 * k)⟩,
            (mem_BGrading_iff k _).mpr (homComp_mem (2 * k) y)⟩ n = 0 :=
        DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)
      rw [h0]; rfl

instance : DirectSum.Decomposition BGrading where
  decompose' := BDecomposeAux
  left_inv x := by
    apply Subtype.ext
    unfold BDecomposeAux
    rw [map_sum, finset_sum_b_val]
    simp only [DirectSum.coeAddMonoidHom_of]
    set N := max (x : CubicRing).c0.totalDegree
      (max ((x : CubicRing).c1.totalDegree + 1) ((x : CubicRing).c2.totalDegree + 2))
    have hsum := sum_homComp (x : CubicRing)
    have h2 : ∑ k ∈ Finset.range (2 * (N + 1)), homComp k (x : CubicRing) =
        ∑ n ∈ Finset.range (N + 1), homComp (2 * n) (x : CubicRing) := by
      clear hsum
      induction (N + 1) with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih]
        rw [(homComp_mem_B_and_odd x x.2).2 (2 * m + 1) ⟨m, rfl⟩, add_zero]
    rw [← h2]
    conv_rhs => rw [← hsum]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    exact homComp_eq_zero_of_gt x k (by omega)
  right_inv d := by
    ext n
    rw [BDecomposeAux_apply]
    induction d using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, ZeroMemClass.coe_zero, DirectSum.zero_apply]
      exact CubicRing.ext (by simp [homComp]) (by simp [homComp]) (by simp [homComp])
    | of m y =>
      simp only [DirectSum.coeAddMonoidHom_of, homComp_of_mem ((mem_BGrading_iff m _).mp y.2)]
      by_cases hnm : n = m
      · subst hnm; simp
      · have h2 : 2 * n ≠ 2 * m := by omega
        have h0 : DirectSum.of (fun i => ↥(BGrading i)) m y n = 0 :=
          DFinsupp.single_eq_of_ne hnm
        rw [if_neg h2, h0]; rfl
    | add u v ihu ihv =>
      rw [map_add, Subring.coe_add, homComp_add, ihu, ihv]
      simp

instance : GradedRing BGrading where

def BZeroHomA : BGrading 0 →+* AGrading 0 where
  toFun x := ⟨(x : BRing), (mem_BGrading_iff 0 _).mp x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def BZeroEquivA : BGrading 0 ≃+* AGrading 0 :=
  RingEquiv.ofBijective BZeroHomA
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : AGrading 0 => z.1) h)),
     fun a => ⟨⟨⟨a.1, Subalgebra.algebraMap_mem BSubalg a⟩, (mem_BGrading_iff 0 _).mpr a.2⟩, rfl⟩⟩

def BZeroEquiv : BGrading 0 ≃+* R0 := BZeroEquivA.trans AZeroEquiv

def bX2 : BRing := ⟨X ^ 2, Algebra.subset_adjoin (by simp [bGens])⟩
def bXY : BRing := ⟨X * Y, Algebra.subset_adjoin (by simp [bGens])⟩
def bY2 : BRing := ⟨Y ^ 2, Algebra.subset_adjoin (by simp [bGens])⟩
def bXZ : BRing := ⟨X * Z, Algebra.subset_adjoin (by simp [bGens])⟩
def bYZ : BRing := ⟨Y * Z, Algebra.subset_adjoin (by simp [bGens])⟩
def bTZ2 : BRing := ⟨T * Z ^ 2, Algebra.subset_adjoin (by simp [bGens])⟩

lemma bX2_mem : bX2 ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bX2).mpr (bGens_mem_A2 (X ^ 2) (by simp [bGens]))
lemma bXY_mem : bXY ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bXY).mpr (bGens_mem_A2 (X * Y) (by simp [bGens]))
lemma bY2_mem : bY2 ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bY2).mpr (bGens_mem_A2 (Y ^ 2) (by simp [bGens]))
lemma bXZ_mem : bXZ ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bXZ).mpr (bGens_mem_A2 (X * Z) (by simp [bGens]))
lemma bYZ_mem : bYZ ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bYZ).mpr (bGens_mem_A2 (Y * Z) (by simp [bGens]))
lemma bTZ2_mem : bTZ2 ∈ BGrading 1 :=
  (mem_BGrading_iff 1 bTZ2).mpr (bGens_mem_A2 (T * Z ^ 2) (by simp [bGens]))

lemma adjoin_bGens_eq_top :
    Algebra.adjoin (BGrading 0) ({bX2, bXY, bY2, bXZ, bYZ, bTZ2} : Set BRing) = ⊤ := by
  rw [eq_top_iff]
  intro ⟨x, hx⟩ _
  let S : Subalgebra (BGrading 0) BRing :=
    Algebra.adjoin (BGrading 0) ({bX2, bXY, bY2, bXZ, bYZ, bTZ2} : Set BRing)
  suffices h : ∀ (y : CubicRing) (hy : y ∈ BSubalg), (⟨y, hy⟩ : BRing) ∈ S from h x hx
  intro y hy
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · intro g hg
    simp only [bGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Algebra.subset_adjoin (by simp [bX2, bXY, bY2, bXZ, bYZ, bTZ2])
  · intro c
    have hc : (⟨algebraMap (AGrading 0) CubicRing c, Subalgebra.algebraMap_mem BSubalg c⟩ : BRing) =
        (BZeroEquivA.symm c : BRing) := by
      have h := BZeroEquivA.apply_symm_apply c
      exact Subtype.ext (congrArg (fun z : AGrading 0 => z.1) h).symm
    rw [hc]
    exact Subalgebra.algebraMap_mem S (BZeroEquivA.symm c)
  · intro u v hu hv ihu ihv
    have : (⟨u + v, add_mem hu hv⟩ : BRing) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [this]; exact add_mem ihu ihv
  · intro u v hu hv ihu ihv
    have : (⟨u * v, mul_mem hu hv⟩ : BRing) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [this]; exact mul_mem ihu ihv

instance : Algebra.FiniteType (BGrading 0) BRing :=
  ⟨⟨{bX2, bXY, bY2, bXZ, bYZ, bTZ2}, by simpa using adjoin_bGens_eq_top⟩⟩

/-! ### Stage 2: Schemes `Y = Proj AGrading`, `X = Proj BGrading`, and blowup `v : X ⟶ Y` -/

lemma X_ne_zero : X ≠ 0 := by
  intro h
  have hc := congrArg CubicRing.c0 h
  exact MvPolynomial.X_ne_zero (0 : Fin 2) hc

lemma Z_ne_zero : Z ≠ 0 := by
  intro h
  have hc := congrArg CubicRing.c0 h
  exact MvPolynomial.X_ne_zero (1 : Fin 2) hc

lemma T_ne_zero : T ≠ 0 := by
  intro h
  have hc := congrArg (fun a : CubicRing => MvPolynomial.constantCoeff a.c0) h
  simp [T, ofR0, ofR2] at hc

lemma bX2_ne_zero : bX2 ≠ 0 := fun h =>
  pow_ne_zero 2 X_ne_zero (congrArg Subtype.val h)

lemma bXZ_ne_zero : bXZ ≠ 0 := fun h =>
  mul_ne_zero X_ne_zero Z_ne_zero (congrArg Subtype.val h)

lemma bTZ2_ne_zero : bTZ2 ≠ 0 := fun h =>
  mul_ne_zero T_ne_zero (pow_ne_zero 2 Z_ne_zero) (congrArg Subtype.val h)

abbrev FracA : Type := FractionRing CubicRing

def awayAToFrac (f : CubicRing) (hf : f ≠ 0) : Away AGrading f →+* FracA :=
  (IsLocalization.Away.lift f
    (IsUnit.mk0 (algebraMap CubicRing FracA f)
      (fun h => hf (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))))).comp
    (algebraMap (Away AGrading f) (Localization.Away f))

def awayBToFrac (g : BRing) (hg : g ≠ 0) : Away BGrading g →+* FracA :=
  (IsLocalization.Away.lift g
    (IsUnit.mk0 (algebraMap CubicRing FracA (g : CubicRing))
      (fun h => hg (Subtype.ext (IsFractionRing.injective CubicRing FracA
        (h.trans (map_zero _).symm)))))
    (g := (algebraMap CubicRing FracA).comp BSubring.subtype)).comp
    (algebraMap (Away BGrading g) (Localization.Away g))

lemma awayAToFrac_mk {d : ℕ} {f : CubicRing} (hf : f ≠ 0) (hf_mem : f ∈ AGrading d)
    (n : ℕ) (a : CubicRing) (ha : a ∈ AGrading (n • d)) :
    awayAToFrac f hf (Away.mk AGrading hf_mem n a ha) =
      algebraMap CubicRing FracA a / (algebraMap CubicRing FracA f) ^ n := by
  unfold awayAToFrac
  rw [RingHom.comp_apply]
  change IsLocalization.Away.lift f _ (Away.mk AGrading hf_mem n a ha).val = _
  rw [Away.val_mk]
  let fn : Submonoid.powers f := ⟨f ^ n, ⟨n, rfl⟩⟩
  have hmk : Localization.mk a fn =
      algebraMap CubicRing (Localization.Away f) a * Localization.mk 1 fn := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  rw [hmk, map_mul, IsLocalization.Away.lift_eq]
  have hunit : algebraMap CubicRing FracA f ≠ 0 :=
    fun h => hf (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
  rw [eq_div_iff (pow_ne_zero n hunit), mul_assoc]
  have hinv : IsLocalization.Away.lift f
      (IsUnit.mk0 (algebraMap CubicRing FracA f) hunit) (Localization.mk 1 fn) *
        (algebraMap CubicRing FracA f) ^ n = 1 := by
    have hpow : (algebraMap CubicRing FracA f) ^ n =
        IsLocalization.Away.lift f (IsUnit.mk0 (algebraMap CubicRing FracA f) hunit)
          (algebraMap CubicRing (Localization.Away f) (f ^ n)) := by
      rw [IsLocalization.Away.lift_eq, map_pow]
    rw [hpow, ← map_mul]
    have h1 : Localization.mk (1 : CubicRing) fn *
        algebraMap CubicRing (Localization.Away f) (f ^ n) = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
      exact Localization.mk_self fn
    rw [h1, map_one]
  rw [hinv, mul_one]

lemma awayBToFrac_mk {d : ℕ} {g : BRing} (hg : g ≠ 0) (hg_mem : g ∈ BGrading d)
    (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • d)) :
    awayBToFrac g hg (Away.mk BGrading hg_mem n b hb) =
      algebraMap CubicRing FracA (b : CubicRing) /
        (algebraMap CubicRing FracA (g : CubicRing)) ^ n := by
  unfold awayBToFrac
  rw [RingHom.comp_apply]
  change IsLocalization.Away.lift g _ (Away.mk BGrading hg_mem n b hb).val = _
  rw [Away.val_mk]
  let gn : Submonoid.powers g := ⟨g ^ n, ⟨n, rfl⟩⟩
  have hmk : Localization.mk b gn =
      algebraMap BRing (Localization.Away g) b * Localization.mk 1 gn := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  have hunit : algebraMap CubicRing FracA (g : CubicRing) ≠ 0 :=
    fun h => hg (Subtype.ext (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm)))
  let liftG : Localization.Away g →+* FracA :=
    IsLocalization.Away.lift g
      (IsUnit.mk0 (algebraMap CubicRing FracA (g : CubicRing)) hunit)
      (g := (algebraMap CubicRing FracA).comp BSubring.subtype)
  have hlift_b : liftG (algebraMap BRing (Localization.Away g) b) =
      algebraMap CubicRing FracA (b : CubicRing) :=
    IsLocalization.Away.lift_eq (S := Localization.Away g) (x := g)
      (g := (algebraMap CubicRing FracA).comp BSubring.subtype) _ b
  change liftG (Localization.mk b gn) = _
  rw [hmk, map_mul, hlift_b, eq_div_iff (pow_ne_zero n hunit), mul_assoc]
  have hinv : liftG (Localization.mk 1 gn) *
      (algebraMap CubicRing FracA (g : CubicRing)) ^ n = 1 := by
    have hpow : (algebraMap CubicRing FracA (g : CubicRing)) ^ n =
        liftG (algebraMap BRing (Localization.Away g) (g ^ n)) := by
      have h := IsLocalization.Away.lift_eq (S := Localization.Away g) (x := g)
        (g := (algebraMap CubicRing FracA).comp BSubring.subtype)
        (IsUnit.mk0 (algebraMap CubicRing FracA (g : CubicRing)) hunit) (g ^ n)
      simpa [liftG, map_pow] using h.symm
    rw [hpow, ← map_mul]
    have h1 : Localization.mk (1 : BRing) gn *
        algebraMap BRing (Localization.Away g) (g ^ n) = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
      exact Localization.mk_self gn
    rw [h1, map_one]
  rw [hinv, mul_one]

lemma awayAToFrac_injective {d : ℕ} {f : CubicRing} (hf : f ≠ 0) (hf_mem : f ∈ AGrading d) :
    Function.Injective (awayAToFrac f hf) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading hf_mem z
  rw [awayAToFrac_mk hf hf_mem] at hz
  have hunit : algebraMap CubicRing FracA f ≠ 0 :=
    fun h => hf (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
  have ha0 : algebraMap CubicRing FracA a = 0 := by
    rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero n hunit)] at hz
  have ha' : a = 0 := IsFractionRing.injective CubicRing FracA (ha0.trans (map_zero _).symm)
  subst ha'
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]

lemma awayBToFrac_injective {d : ℕ} {g : BRing} (hg : g ≠ 0) (hg_mem : g ∈ BGrading d) :
    Function.Injective (awayBToFrac g hg) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading hg_mem z
  rw [awayBToFrac_mk hg hg_mem] at hz
  have hunit : algebraMap CubicRing FracA (g : CubicRing) ≠ 0 :=
    fun h => hg (Subtype.ext (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm)))
  have hb0 : algebraMap CubicRing FracA (b : CubicRing) = 0 := by
    rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero n hunit)] at hz
  have hb' : b = 0 :=
    Subtype.ext (IsFractionRing.injective CubicRing FracA (hb0.trans (map_zero _).symm))
  subst hb'
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]

lemma awayAToFrac_awayMap {d e : ℕ} {f g x : CubicRing} (hf : f ≠ 0) (hx : x ≠ 0)
    (hf_mem : f ∈ AGrading d) (hg_mem : g ∈ AGrading e) (hfx : x = f * g)
    (z : Away AGrading f) :
    awayAToFrac x hx (awayMap AGrading hg_mem hfx z) = awayAToFrac f hf z := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading hf_mem z
  rw [awayMap_mk, awayAToFrac_mk hx, awayAToFrac_mk hf hf_mem]
  have hunit_f : algebraMap CubicRing FracA f ≠ 0 :=
    fun h => hf (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
  have hg : g ≠ 0 := fun h => hx (by rw [hfx, h, mul_zero])
  have hunit_g : algebraMap CubicRing FracA g ≠ 0 :=
    fun h => hg (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
  rw [hfx, map_mul, map_mul, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero n hunit_g)]

lemma awayBToFrac_awayMap {d e : ℕ} {f g x : BRing} (hf : f ≠ 0) (hx : x ≠ 0)
    (hf_mem : f ∈ BGrading d) (hg_mem : g ∈ BGrading e) (hfx : x = f * g)
    (z : Away BGrading f) :
    awayBToFrac x hx (awayMap BGrading hg_mem hfx z) = awayBToFrac f hf z := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading hf_mem z
  rw [awayMap_mk, awayBToFrac_mk hx, awayBToFrac_mk hf hf_mem]
  have hg : g ≠ 0 := fun h => hx (by rw [hfx, h, mul_zero])
  have hunit_g : algebraMap CubicRing FracA (g : CubicRing) ≠ 0 :=
    fun h => hg (Subtype.ext (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm)))
  have hfx' : (x : CubicRing) = (f : CubicRing) * (g : CubicRing) := congrArg Subtype.val hfx
  rw [hfx', Subring.coe_mul, Subring.coe_pow, map_mul, map_mul, map_pow, mul_pow,
      mul_div_mul_right _ _ (pow_ne_zero n hunit_g)]

lemma awayAToFrac_fromZero {d : ℕ} {f : CubicRing} (hf : f ≠ 0) (hf_mem : f ∈ AGrading d)
    (c : AGrading 0) :
    awayAToFrac f hf (fromZeroRingHom AGrading (Submonoid.powers f) c) =
      algebraMap CubicRing FracA (c : CubicRing) := by
  have heq : fromZeroRingHom AGrading (Submonoid.powers f) c =
      Away.mk AGrading hf_mem 0 c.1 (by simp [c.2]) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]; rfl
  rw [heq, awayAToFrac_mk hf hf_mem, pow_zero, div_one]

lemma awayBToFrac_fromZero {d : ℕ} {g : BRing} (hg : g ≠ 0) (hg_mem : g ∈ BGrading d)
    (c : BGrading 0) :
    awayBToFrac g hg (fromZeroRingHom BGrading (Submonoid.powers g) c) =
      algebraMap CubicRing FracA ((c : BRing) : CubicRing) := by
  have heq : fromZeroRingHom BGrading (Submonoid.powers g) c =
      Away.mk BGrading hg_mem 0 c.1 (by simp [c.2]) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]; rfl
  rw [heq, awayBToFrac_mk hg hg_mem, pow_zero, div_one]

/-- Construct a ring hom between subrings of `F` from range inclusion. -/
def liftFracHom {R S F : Type*} [CommRing R] [CommRing S] [CommRing F]
    (iR : R →+* F) (iS : S →+* F) (hiS : Function.Injective iS)
    (h : ∀ r : R, ∃ s : S, iS s = iR r) : R →+* S where
  toFun r := (h r).choose
  map_one' := hiS (by rw [(h 1).choose_spec, map_one, map_one])
  map_zero' := hiS (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' x y := hiS (by
    rw [(h (x + y)).choose_spec, map_add, map_add, (h x).choose_spec, (h y).choose_spec])
  map_mul' x y := hiS (by
    rw [(h (x * y)).choose_spec, map_mul, map_mul, (h x).choose_spec, (h y).choose_spec])

lemma liftFracHom_spec {R S F : Type*} [CommRing R] [CommRing S] [CommRing F]
    (iR : R →+* F) (iS : S →+* F) (hiS : Function.Injective iS)
    (h : ∀ r : R, ∃ s : S, iS s = iR r) (r : R) :
    iS (liftFracHom iR iS hiS h r) = iR r :=
  (h r).choose_spec

/-! ### Monomial membership lemmas for `BSubalg` -/

lemma ofR0_mem_B (r : R0) : ofR0 r ∈ BSubalg :=
  Subalgebra.algebraMap_mem BSubalg ⟨ofR0 r, (mem_AGrading_zero_iff _).mpr ⟨r, rfl⟩⟩

lemma T_mem_B : T ∈ BSubalg := ofR0_mem_B Polynomial.X

lemma ofR2_monomial (s : Fin 2 →₀ ℕ) (c : R0) :
    ofR2 (MvPolynomial.monomial s c) = ofR0 c * X ^ (s 0) * Z ^ (s 1) := by
  have hm : MvPolynomial.monomial s c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
    rw [Finset.prod_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
    simp [mul_assoc]
  rw [hm, map_mul, map_mul, map_pow, map_pow]
  rfl

lemma mul_homog_R2_ind {d : ℕ} {r : R2} (hr : r.IsHomogeneous d) (P : CubicRing → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hmono : ∀ (c : R0) (i j : ℕ), i + j = d → P (ofR0 c * X ^ i * Z ^ j)) :
    P (ofR2 r) := by
  have hsum : r = ∑ s ∈ r.support, MvPolynomial.monomial s (MvPolynomial.coeff s r) :=
    MvPolynomial.as_sum r
  rw [hsum, map_sum]
  refine Finset.sum_induction _ P hadd h0 fun s hs => ?_
  rw [ofR2_monomial]
  have hdeg : s 0 + s 1 = d := by
    have h1 := hr (MvPolynomial.mem_support_iff.mp hs)
    have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
    have hsum2 : (s.sum fun i c => c • (1 : Fin 2 → ℕ) i) = s 0 + s 1 := by
      rw [Finsupp.sum, Finset.sum_subset hsub (fun x _ hx => by
        simp [Finsupp.notMem_support_iff.mp hx])]
      simp
    rwa [Finsupp.weight_apply, hsum2] at h1
  exact hmono (MvPolynomial.coeff s r) (s 0) (s 1) hdeg

lemma mul_X_pow_mem_B {n : ℕ} {a : CubicRing} (ha : a ∈ AGrading n) :
    a * X ^ n ∈ BSubalg := by
  rw [mem_AGrading_iff] at ha
  rw [eq_decomp a, add_mul, add_mul]
  have hX2 : X ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hXY : X * Y ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hY2 : Y ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hXZ : X * Z ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  refine add_mem (add_mem ?_ ?_) ?_
  · exact mul_homog_R2_ind ha.1 (fun x => x * X ^ n ∈ BSubalg) (by simp)
      (fun u v hu hv => by rw [add_mul]; exact add_mem hu hv)
      (fun c i j hij => by
        have heq : ofR0 c * X ^ i * Z ^ j * X ^ n =
            ofR0 c * (X ^ 2) ^ i * (X * Z) ^ j := by
          rw [← hij, pow_add]; ring
        rw [heq]; exact mul_mem (mul_mem (ofR0_mem_B c) (pow_mem hX2 i)) (pow_mem hXZ j))
  · by_cases hn : n = 0
    · simp [hn] at ha; simp [ha.2.1]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.1 (fun x => x * Y * X ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          have heq : ofR0 c * X ^ i * Z ^ j * Y * X ^ n =
              ofR0 c * (X * Y) * (X ^ 2) ^ i * (X * Z) ^ j := by
            have hn' : n = i + j + 1 := by omega
            rw [hn', pow_add, pow_add, pow_one]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (ofR0_mem_B c) hXY) (pow_mem hX2 i)) (pow_mem hXZ j))
  · by_cases hn : n ≤ 1
    · simp [hn] at ha; simp [ha.2.2]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.2 (fun x => x * Y ^ 2 * X ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          have heq : ofR0 c * X ^ i * Z ^ j * Y ^ 2 * X ^ n =
              ofR0 c * Y ^ 2 * (X ^ 2) ^ (i + 1) * (X * Z) ^ j := by
            have hn' : n = i + j + 2 := by omega
            rw [hn', pow_add, pow_add, pow_succ]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (ofR0_mem_B c) hY2) (pow_mem hX2 (i + 1)))
            (pow_mem hXZ j))

lemma mul_TZ_pow_mem_B {n : ℕ} {a : CubicRing} (ha : a ∈ AGrading n) :
    a * (T * Z) ^ n ∈ BSubalg := by
  rw [mem_AGrading_iff] at ha
  rw [eq_decomp a, add_mul, add_mul]
  have hXZ : X * Z ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hYZ : Y * Z ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hTZ2 : T * Z ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  refine add_mem (add_mem ?_ ?_) ?_
  · exact mul_homog_R2_ind ha.1 (fun x => x * (T * Z) ^ n ∈ BSubalg) (by simp)
      (fun u v hu hv => by rw [add_mul]; exact add_mem hu hv)
      (fun c i j hij => by
        have heq : ofR0 c * X ^ i * Z ^ j * (T * Z) ^ n =
            ofR0 c * T ^ i * (X * Z) ^ i * (T * Z ^ 2) ^ j := by
          rw [← hij, pow_add]; ring
        rw [heq]
        exact mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B i)) (pow_mem hXZ i))
          (pow_mem hTZ2 j))
  · by_cases hn : n = 0
    · simp [hn] at ha; simp [ha.2.1]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.1 (fun x => x * Y * (T * Z) ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          have heq : ofR0 c * X ^ i * Z ^ j * Y * (T * Z) ^ n =
              ofR0 c * T ^ (i + 1) * (Y * Z) * (X * Z) ^ i * (T * Z ^ 2) ^ j := by
            have hn' : n = i + j + 1 := by omega
            rw [hn', pow_add, pow_add, pow_succ]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B (i + 1))) hYZ)
            (pow_mem hXZ i)) (pow_mem hTZ2 j))
  · by_cases hn : n ≤ 1
    · simp [hn] at ha; simp [ha.2.2]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.2 (fun x => x * Y ^ 2 * (T * Z) ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          have heq : ofR0 c * X ^ i * Z ^ j * Y ^ 2 * (T * Z) ^ n =
              ofR0 c * T ^ (i + 2) * (Y * Z) ^ 2 * (X * Z) ^ i * (T * Z ^ 2) ^ j := by
            have hn' : n = i + j + 2 := by omega
            rw [hn', pow_add, pow_add, pow_add]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B (i + 2)))
            (pow_mem hYZ 2)) (pow_mem hXZ i)) (pow_mem hTZ2 j))

lemma mul_TXZ_pow_mem_B {n : ℕ} {a : CubicRing} (ha : a ∈ AGrading (2 * n)) :
    a * (T * X * Z) ^ n ∈ BSubalg := by
  rw [mem_AGrading_iff] at ha
  rw [eq_decomp a, add_mul, add_mul]
  have hX2 : X ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hXY : X * Y ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hY2 : Y ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hXZ : X * Z ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hYZ : Y * Z ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  have hTZ2 : T * Z ^ 2 ∈ BSubalg := Algebra.subset_adjoin (by simp [bGens])
  refine add_mem (add_mem ?_ ?_) ?_
  · exact mul_homog_R2_ind ha.1 (fun x => x * (T * X * Z) ^ n ∈ BSubalg) (by simp)
      (fun u v hu hv => by rw [add_mul]; exact add_mem hu hv)
      (fun c i j hij => by
        by_cases hi : n ≤ i
        · obtain ⟨d, rfl⟩ : ∃ d, i = n + d := ⟨i - n, by omega⟩
          have heq : ofR0 c * X ^ (n + d) * Z ^ j * (T * X * Z) ^ n =
              ofR0 c * T ^ n * (X ^ 2) ^ d * (X * Z) ^ (2 * n - d) := by
            have h1 : 2 * n - d = j + n := by omega
            have h2 : n + d + n = 2 * d + (j + n) := by omega
            rw [h1, mul_pow, mul_pow, mul_pow]
            calc ofR0 c * X ^ (n + d) * Z ^ j * (T ^ n * X ^ n * Z ^ n)
                = ofR0 c * T ^ n * X ^ (n + d + n) * Z ^ (j + n) := by
                    rw [pow_add, pow_add]; ring
              _ = ofR0 c * T ^ n * X ^ (2 * d + (j + n)) * Z ^ (j + n) := by rw [h2]
              _ = ofR0 c * T ^ n * (X ^ 2) ^ d * (X ^ (j + n) * Z ^ (j + n)) := by
                    rw [pow_add, pow_mul]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B n))
            (pow_mem hX2 d)) (pow_mem hXZ (2 * n - d))
        · set d := n - i
          have heq : ofR0 c * X ^ i * Z ^ j * (T * X * Z) ^ n =
              ofR0 c * T ^ (n - d) * (X * Z) ^ (i + n) * (T * Z ^ 2) ^ d := by
            have h1 : (n - d) + d = n := by omega
            have h2 : (i + n) + 2 * d = j + n := by omega
            rw [mul_pow, mul_pow, mul_pow, mul_pow]
            calc ofR0 c * X ^ i * Z ^ j * (T ^ n * X ^ n * Z ^ n)
                = ofR0 c * T ^ ((n - d) + d) * X ^ (i + n) * Z ^ (j + n) := by
                    rw [h1, pow_add, pow_add]; ring
              _ = ofR0 c * T ^ ((n - d) + d) * X ^ (i + n) * Z ^ ((i + n) + 2 * d) := by rw [h2]
              _ = ofR0 c * T ^ (n - d) * (X ^ (i + n) * Z ^ (i + n)) *
                    (T ^ d * (Z ^ 2) ^ d) := by
                    rw [pow_add, pow_add, pow_add, pow_mul]; ring
          rw [heq]
          exact mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B (n - d)))
            (pow_mem hXZ (i + n))) (pow_mem hTZ2 d))
  · by_cases hn : 2 * n = 0
    · simp [hn] at ha; simp [ha.2.1]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.1 (fun x => x * Y * (T * X * Z) ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          by_cases hi : n ≤ i
          · set d := i - n
            have heq : ofR0 c * X ^ i * Z ^ j * Y * (T * X * Z) ^ n =
                ofR0 c * T ^ n * (X * Y) * (X ^ 2) ^ d * (X * Z) ^ (j + n) := by
              have h2 : i + n = 1 + 2 * d + (j + n) := by omega
              rw [mul_pow, mul_pow, mul_pow]
              calc ofR0 c * X ^ i * Z ^ j * Y * (T ^ n * X ^ n * Z ^ n)
                  = ofR0 c * T ^ n * Y * X ^ (i + n) * Z ^ (j + n) := by
                      rw [pow_add, pow_add]; ring
                _ = ofR0 c * T ^ n * Y * X ^ (1 + 2 * d + (j + n)) * Z ^ (j + n) := by rw [h2]
                _ = ofR0 c * T ^ n * (X * Y) * (X ^ 2) ^ d *
                      (X ^ (j + n) * Z ^ (j + n)) := by
                      rw [pow_add, pow_add, pow_one, pow_mul]; ring
            rw [heq]
            exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B n)) hXY)
              (pow_mem hX2 d)) (pow_mem hXZ (j + n))
          · set d := n - 1 - i
            have heq : ofR0 c * X ^ i * Z ^ j * Y * (T * X * Z) ^ n =
                ofR0 c * T ^ (n - d) * (Y * Z) * (X * Z) ^ (i + n) * (T * Z ^ 2) ^ d := by
              have h1 : (n - d) + d = n := by omega
              have h2 : 1 + (i + n) + 2 * d = j + n := by omega
              rw [mul_pow, mul_pow, mul_pow, mul_pow]
              calc ofR0 c * X ^ i * Z ^ j * Y * (T ^ n * X ^ n * Z ^ n)
                  = ofR0 c * T ^ ((n - d) + d) * Y * X ^ (i + n) * Z ^ (j + n) := by
                      rw [h1, pow_add, pow_add]; ring
                _ = ofR0 c * T ^ ((n - d) + d) * Y * X ^ (i + n) *
                      Z ^ (1 + (i + n) + 2 * d) := by rw [h2]
                _ = ofR0 c * T ^ (n - d) * (Y * Z) * (X ^ (i + n) * Z ^ (i + n)) *
                      (T ^ d * (Z ^ 2) ^ d) := by
                      rw [pow_add, pow_add, pow_add, pow_add, pow_one, pow_mul]; ring
            rw [heq]
            exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B (n - d))) hYZ)
              (pow_mem hXZ (i + n))) (pow_mem hTZ2 d))
  · by_cases hn : 2 * n ≤ 1
    · simp [hn] at ha; simp [ha.2.2]
    · simp only [hn, ↓reduceIte] at ha
      refine mul_homog_R2_ind ha.2.2 (fun x => x * Y ^ 2 * (T * X * Z) ^ n ∈ BSubalg) (by simp)
        (fun u v hu hv => by rw [add_mul, add_mul]; exact add_mem hu hv)
        (fun c i j hij => by
          by_cases hi : n - 1 ≤ i
          · set d := i - (n - 1)
            have heq : ofR0 c * X ^ i * Z ^ j * Y ^ 2 * (T * X * Z) ^ n =
                ofR0 c * T ^ n * Y ^ 2 * (X ^ 2) ^ d * (X * Z) ^ (j + n) := by
              have h2 : i + n = 2 * d + (j + n) := by omega
              rw [mul_pow, mul_pow, mul_pow]
              calc ofR0 c * X ^ i * Z ^ j * Y ^ 2 * (T ^ n * X ^ n * Z ^ n)
                  = ofR0 c * T ^ n * Y ^ 2 * X ^ (i + n) * Z ^ (j + n) := by
                      rw [pow_add, pow_add]; ring
                _ = ofR0 c * T ^ n * Y ^ 2 * X ^ (2 * d + (j + n)) * Z ^ (j + n) := by rw [h2]
                _ = ofR0 c * T ^ n * Y ^ 2 * (X ^ 2) ^ d *
                      (X ^ (j + n) * Z ^ (j + n)) := by
                      rw [pow_add, pow_mul]; ring
            rw [heq]
            exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B n)) hY2)
              (pow_mem hX2 d)) (pow_mem hXZ (j + n))
          · set d := n - 2 - i
            have heq : ofR0 c * X ^ i * Z ^ j * Y ^ 2 * (T * X * Z) ^ n =
                ofR0 c * T ^ (n - d) * (Y * Z) ^ 2 * (X * Z) ^ (i + n) * (T * Z ^ 2) ^ d := by
              have h1 : (n - d) + d = n := by omega
              have h2 : 2 + (i + n) + 2 * d = j + n := by omega
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
              calc ofR0 c * X ^ i * Z ^ j * Y ^ 2 * (T ^ n * X ^ n * Z ^ n)
                  = ofR0 c * T ^ ((n - d) + d) * Y ^ 2 * X ^ (i + n) * Z ^ (j + n) := by
                      rw [h1, pow_add, pow_add]; ring
                _ = ofR0 c * T ^ ((n - d) + d) * Y ^ 2 * X ^ (i + n) *
                      Z ^ (2 + (i + n) + 2 * d) := by rw [h2]
                _ = ofR0 c * T ^ (n - d) * (Y ^ 2 * Z ^ 2) * (X ^ (i + n) * Z ^ (i + n)) *
                      (T ^ d * (Z ^ 2) ^ d) := by
                      rw [pow_add, pow_add, pow_add, pow_mul]; ring
            rw [heq]
            exact mul_mem (mul_mem (mul_mem (mul_mem (ofR0_mem_B c) (pow_mem T_mem_B (n - d)))
              (pow_mem hYZ 2)) (pow_mem hXZ (i + n))) (pow_mem hTZ2 d))

/-! ### Chart ring homomorphisms via `liftFracHom` -/

lemma XZ_mem_A2 : X * Z ∈ AGrading 2 := SetLike.mul_mem_graded X_mem Z_mem
lemma XZ_ne_zero : X * Z ≠ 0 := mul_ne_zero X_ne_zero Z_ne_zero

def r0Hom : Away AGrading X →+* Away BGrading bX2 :=
  liftFracHom (awayAToFrac X X_ne_zero) (awayBToFrac bX2 bX2_ne_zero)
    (awayBToFrac_injective bX2_ne_zero bX2_mem) fun z => by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading X_mem z
      have ha' : a ∈ AGrading n := by simpa using ha
      have hmem : a * X ^ n ∈ BSubalg := mul_X_pow_mem_B ha'
      have hdeg : (⟨a * X ^ n, hmem⟩ : BRing) ∈ BGrading (n • 1) := by
        rw [mem_BGrading_iff, smul_eq_mul, mul_one, two_mul]
        exact SetLike.mul_mem_graded ha' (by simpa using SetLike.pow_mem_graded n X_mem)
      refine ⟨Away.mk BGrading bX2_mem n ⟨a * X ^ n, hmem⟩ hdeg, ?_⟩
      rw [awayBToFrac_mk bX2_ne_zero bX2_mem, awayAToFrac_mk X_ne_zero X_mem]
      have hX : algebraMap CubicRing FracA X ≠ 0 :=
        fun h => X_ne_zero (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
      change algebraMap CubicRing FracA (a * X ^ n) / (algebraMap CubicRing FracA (X ^ 2)) ^ n = _
      rw [map_mul, map_pow, map_pow, ← pow_mul, show 2 * n = n + n by omega, pow_add,
          mul_div_mul_right _ _ (pow_ne_zero n hX)]

def r0InvHom : Away BGrading bX2 →+* Away AGrading X :=
  liftFracHom (awayBToFrac bX2 bX2_ne_zero) (awayAToFrac X X_ne_zero)
    (awayAToFrac_injective X_ne_zero X_mem) fun z => by
      obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading bX2_mem z
      have hb' : (b : CubicRing) ∈ AGrading ((2 * n) • 1) := by
        simpa [mem_BGrading_iff] using hb
      refine ⟨Away.mk AGrading X_mem (2 * n) (b : CubicRing) hb', ?_⟩
      rw [awayAToFrac_mk X_ne_zero X_mem, awayBToFrac_mk bX2_ne_zero bX2_mem]
      change _ = algebraMap CubicRing FracA (b : CubicRing) /
        (algebraMap CubicRing FracA (X ^ 2)) ^ n
      rw [map_pow, ← pow_mul]

def r0Equiv : Away AGrading X ≃+* Away BGrading bX2 where
  toFun := r0Hom
  invFun := r0InvHom
  left_inv z := awayAToFrac_injective X_ne_zero X_mem
    (by simp [r0InvHom, r0Hom, liftFracHom_spec])
  right_inv z := awayBToFrac_injective bX2_ne_zero bX2_mem
    (by simp [r0InvHom, r0Hom, liftFracHom_spec])
  map_mul' := r0Hom.map_mul
  map_add' := r0Hom.map_add

def r1Hom : Away AGrading Z →+* Away BGrading bXZ :=
  liftFracHom (awayAToFrac Z Z_ne_zero) (awayBToFrac bXZ bXZ_ne_zero)
    (awayBToFrac_injective bXZ_ne_zero bXZ_mem) fun z => by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading Z_mem z
      have ha' : a ∈ AGrading n := by simpa using ha
      have hmem : a * X ^ n ∈ BSubalg := mul_X_pow_mem_B ha'
      have hdeg : (⟨a * X ^ n, hmem⟩ : BRing) ∈ BGrading (n • 1) := by
        rw [mem_BGrading_iff, smul_eq_mul, mul_one, two_mul]
        exact SetLike.mul_mem_graded ha' (by simpa using SetLike.pow_mem_graded n X_mem)
      refine ⟨Away.mk BGrading bXZ_mem n ⟨a * X ^ n, hmem⟩ hdeg, ?_⟩
      rw [awayBToFrac_mk bXZ_ne_zero bXZ_mem, awayAToFrac_mk Z_ne_zero Z_mem]
      have hX : algebraMap CubicRing FracA X ≠ 0 :=
        fun h => X_ne_zero (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
      change algebraMap CubicRing FracA (a * X ^ n) /
        (algebraMap CubicRing FracA (X * Z)) ^ n = _
      rw [map_mul, map_pow, map_mul, mul_pow, mul_comm ((algebraMap CubicRing FracA X) ^ n),
          mul_div_mul_right _ _ (pow_ne_zero n hX)]

def r2Hom : Away AGrading Z →+* Away BGrading bTZ2 :=
  liftFracHom (awayAToFrac Z Z_ne_zero) (awayBToFrac bTZ2 bTZ2_ne_zero)
    (awayBToFrac_injective bTZ2_ne_zero bTZ2_mem) fun z => by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading Z_mem z
      have ha' : a ∈ AGrading n := by simpa using ha
      have hmem : a * (T * Z) ^ n ∈ BSubalg := mul_TZ_pow_mem_B ha'
      have hTZ_mem : T * Z ∈ AGrading 1 := by
        simpa using SetLike.mul_mem_graded T_mem Z_mem
      have hdeg : (⟨a * (T * Z) ^ n, hmem⟩ : BRing) ∈ BGrading (n • 1) := by
        rw [mem_BGrading_iff, smul_eq_mul, mul_one, two_mul]
        exact SetLike.mul_mem_graded ha' (by simpa using SetLike.pow_mem_graded n hTZ_mem)
      refine ⟨Away.mk BGrading bTZ2_mem n ⟨a * (T * Z) ^ n, hmem⟩ hdeg, ?_⟩
      rw [awayBToFrac_mk bTZ2_ne_zero bTZ2_mem, awayAToFrac_mk Z_ne_zero Z_mem]
      have hTZ : algebraMap CubicRing FracA (T * Z) ≠ 0 := fun h =>
        mul_ne_zero T_ne_zero Z_ne_zero
          (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
      change algebraMap CubicRing FracA (a * (T * Z) ^ n) /
        (algebraMap CubicRing FracA (T * Z ^ 2)) ^ n = _
      have heq : T * Z ^ 2 = Z * (T * Z) := by ring
      rw [heq, map_mul (algebraMap CubicRing FracA) a, map_pow,
          map_mul (algebraMap CubicRing FracA) Z, mul_pow,
          mul_div_mul_right _ _ (pow_ne_zero n hTZ)]

def r01Hom : Away AGrading (X * Z) →+* Away BGrading (bX2 * bXZ) :=
  liftFracHom (awayAToFrac (X * Z) XZ_ne_zero)
    (awayBToFrac (bX2 * bXZ) (mul_ne_zero bX2_ne_zero bXZ_ne_zero))
    (awayBToFrac_injective (mul_ne_zero bX2_ne_zero bXZ_ne_zero)
      (SetLike.mul_mem_graded bX2_mem bXZ_mem)) fun z => by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading XZ_mem_A2 z
      have ha' : a ∈ AGrading (2 * n) := by simpa [smul_eq_mul, mul_comm] using ha
      have hmem : a * X ^ (2 * n) ∈ BSubalg := mul_X_pow_mem_B ha'
      have hdeg : (⟨a * X ^ (2 * n), hmem⟩ : BRing) ∈ BGrading (n • (1 + 1)) := by
        rw [mem_BGrading_iff, smul_eq_mul]
        have h4 : 2 * (n * (1 + 1)) = 2 * n + 2 * n := by omega
        rw [h4]
        exact SetLike.mul_mem_graded ha' (by simpa using SetLike.pow_mem_graded (2 * n) X_mem)
      refine ⟨Away.mk BGrading (SetLike.mul_mem_graded bX2_mem bXZ_mem) n
        ⟨a * X ^ (2 * n), hmem⟩ hdeg, ?_⟩
      rw [awayBToFrac_mk (mul_ne_zero bX2_ne_zero bXZ_ne_zero)
            (SetLike.mul_mem_graded bX2_mem bXZ_mem),
          awayAToFrac_mk XZ_ne_zero XZ_mem_A2]
      have hX : algebraMap CubicRing FracA X ≠ 0 :=
        fun h => X_ne_zero (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
      change algebraMap CubicRing FracA (a * X ^ (2 * n)) /
        (algebraMap CubicRing FracA (X ^ 2 * (X * Z))) ^ n = _
      have heq : X ^ 2 * (X * Z) = (X * Z) * X ^ 2 := by ring
      rw [heq, map_mul (algebraMap CubicRing FracA) a, map_pow,
          map_mul (algebraMap CubicRing FracA) (X * Z), mul_pow, map_pow, ← pow_mul,
          mul_div_mul_right _ _ (pow_ne_zero (2 * n) hX)]

def r02Hom : Away AGrading (X * Z) →+* Away BGrading (bX2 * bTZ2) :=
  liftFracHom (awayAToFrac (X * Z) XZ_ne_zero)
    (awayBToFrac (bX2 * bTZ2) (mul_ne_zero bX2_ne_zero bTZ2_ne_zero))
    (awayBToFrac_injective (mul_ne_zero bX2_ne_zero bTZ2_ne_zero)
      (SetLike.mul_mem_graded bX2_mem bTZ2_mem)) fun z => by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective AGrading XZ_mem_A2 z
      have ha' : a ∈ AGrading (2 * n) := by simpa [smul_eq_mul, mul_comm] using ha
      have hmem : a * (T * X * Z) ^ n ∈ BSubalg := mul_TXZ_pow_mem_B ha'
      have hTXZ_mem : T * X * Z ∈ AGrading 2 := by
        have h1 : T * X ∈ AGrading 1 := by simpa using SetLike.mul_mem_graded T_mem X_mem
        exact SetLike.mul_mem_graded h1 Z_mem
      have hpow : (T * X * Z) ^ n ∈ AGrading (n * 2) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded n hTXZ_mem
      have hdeg : (⟨a * (T * X * Z) ^ n, hmem⟩ : BRing) ∈ BGrading (n • (1 + 1)) := by
        rw [mem_BGrading_iff, smul_eq_mul]
        have h4 : 2 * (n * (1 + 1)) = 2 * n + n * 2 := by omega
        rw [h4]
        exact SetLike.mul_mem_graded ha' hpow
      refine ⟨Away.mk BGrading (SetLike.mul_mem_graded bX2_mem bTZ2_mem) n
        ⟨a * (T * X * Z) ^ n, hmem⟩ hdeg, ?_⟩
      rw [awayBToFrac_mk (mul_ne_zero bX2_ne_zero bTZ2_ne_zero)
            (SetLike.mul_mem_graded bX2_mem bTZ2_mem),
          awayAToFrac_mk XZ_ne_zero XZ_mem_A2]
      have hTXZ : algebraMap CubicRing FracA (T * X * Z) ≠ 0 := fun h =>
        mul_ne_zero (mul_ne_zero T_ne_zero X_ne_zero) Z_ne_zero
          (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
      change algebraMap CubicRing FracA (a * (T * X * Z) ^ n) /
        (algebraMap CubicRing FracA (X ^ 2 * (T * Z ^ 2))) ^ n = _
      have heq : X ^ 2 * (T * Z ^ 2) = (X * Z) * (T * X * Z) := by ring
      rw [heq, map_mul (algebraMap CubicRing FracA) a, map_pow,
          map_mul (algebraMap CubicRing FracA) (X * Z), mul_pow,
          mul_div_mul_right _ _ (pow_ne_zero n hTXZ)]

/-! ### Open covers and scheme morphisms `X --v--> Y --q--> 𝔸¹_ℚ` -/

lemma iSup_basicOpen_eq_top_of_radical {σ A : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {ι : Type*} (f : ι → A)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (Ideal.span (Set.range f)).radical) :
    ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤ := by
  refine top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
  by_contra! H
  simp only [Proj.mem_basicOpen, Decidable.not_not] at H
  have hle : Ideal.span (Set.range f) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact H i
  have hrad : (Ideal.span (Set.range f)).radical ≤ x.asHomogeneousIdeal.toIdeal := by
    intro a ⟨n, hn⟩
    exact x.isPrime.mem_of_pow_mem n (hle hn)
  exact x.not_irrelevant_le (hf.trans hrad)

def coverGenX : Fin 3 → BRing := ![bX2, bXZ, bTZ2]

lemma coverGenX_mem (i : Fin 3) : coverGenX i ∈ BGrading 1 := by
  fin_cases i
  · exact bX2_mem
  · exact bXZ_mem
  · exact bTZ2_mem

lemma coverGenX_ne_zero (i : Fin 3) : coverGenX i ≠ 0 := by
  fin_cases i
  · exact bX2_ne_zero
  · exact bXZ_ne_zero
  · exact bTZ2_ne_zero

lemma irrelevant_B_le_radical :
    (HomogeneousIdeal.irrelevant BGrading).toIdeal ≤
      (Ideal.span (Set.range coverGenX)).radical := by
  set I := Ideal.span (Set.range coverGenX)
  have h0 : bX2 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h1 : bXZ ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have h2 : bTZ2 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hXY_rad : bXY ∈ I.radical := ⟨2, by
    have : bXY ^ 2 = bX2 * bY2 := Subtype.ext (by simp [bXY, bX2, bY2]; ring)
    rw [this]; exact Ideal.mul_mem_right _ _ h0⟩
  have hYZ_rad : bYZ ∈ I.radical := ⟨3, by
    have : bYZ ^ 3 = -(bXZ ^ 3) - bTZ2 ^ 3 := Subtype.ext (by
      simp only [Subring.coe_pow, AddSubgroupClass.coe_sub, Subring.coe_neg, bYZ, bXZ, bTZ2]
      have h := Y_cube
      calc (Y * Z) ^ 3 = Y ^ 3 * Z ^ 3 := by ring
        _ = -(X ^ 3 + T ^ 3 * Z ^ 3) * Z ^ 3 := by rw [h]
        _ = -((X * Z) ^ 3) - (T * Z ^ 2) ^ 3 := by ring)
    rw [this]
    exact sub_mem (neg_mem (Ideal.pow_mem_of_mem I h1 3 (by omega)))
      (Ideal.pow_mem_of_mem I h2 3 (by omega))⟩
  have hY2_rad : bY2 ∈ I.radical := ⟨3, by
    have hT3 : T ^ 3 ∈ BSubalg := pow_mem T_mem_B 3
    have : bY2 ^ 3 = bX2 ^ 3 + ⟨2 * T ^ 3, mul_mem (natCast_mem BSubalg 2) hT3⟩ * bXZ ^ 3 +
        ⟨T ^ 3, hT3⟩ * bTZ2 ^ 3 := Subtype.ext (by
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, bY2, bX2, bXZ, bTZ2]
      have h := Y_cube
      calc (Y ^ 2) ^ 3 = (Y ^ 3) ^ 2 := by ring
        _ = (-(X ^ 3 + T ^ 3 * Z ^ 3)) ^ 2 := by rw [h]
        _ = (X ^ 2) ^ 3 + 2 * T ^ 3 * (X * Z) ^ 3 + T ^ 3 * (T * Z ^ 2) ^ 3 := by ring)
    rw [this]
    exact add_mem (add_mem (Ideal.pow_mem_of_mem I h0 3 (by omega))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem I h1 3 (by omega))))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem I h2 3 (by omega)))⟩
  have hgens_rad : ∀ g ∈ ({bX2, bXY, bY2, bXZ, bYZ, bTZ2} : Set BRing), g ∈ I.radical := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ideal.le_radical h0
    · exact hXY_rad
    · exact hY2_rad
    · exact Ideal.le_radical h1
    · exact hYZ_rad
    · exact Ideal.le_radical h2
  -- Show any element of BGrading n (n ≥ 1) is in I.radical
  intro x hx
  change x ∈ HomogeneousIdeal.irrelevant BGrading at hx
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
  have hsub : x - GradedRing.projZeroRingHom BGrading x ∈ I.radical := by
    have hmem : x ∈ Algebra.adjoin (BGrading 0) ({bX2, bXY, bY2, bXZ, bYZ, bTZ2} : Set BRing) := by
      rw [adjoin_bGens_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · intro g hg
      have hg0 : GradedRing.projZeroRingHom BGrading g = 0 := by
        have hg1 : g ∈ BGrading 1 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
          · exact bX2_mem
          · exact bXY_mem
          · exact bY2_mem
          · exact bXZ_mem
          · exact bYZ_mem
          · exact bTZ2_mem
        rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_ne BGrading hg1 (by decide : 1 ≠ 0)
      rw [hg0, sub_zero]
      exact hgens_rad g hg
    · intro c
      have hc0 : GradedRing.projZeroRingHom BGrading (algebraMap (BGrading 0) BRing c) =
          algebraMap (BGrading 0) BRing c := by
        rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_same BGrading c.2
      rw [hc0, sub_self]
      exact zero_mem _
    · intro u v _ _ ihu ihv
      rw [map_add, show u + v - (GradedRing.projZeroRingHom BGrading u +
          GradedRing.projZeroRingHom BGrading v) =
          (u - GradedRing.projZeroRingHom BGrading u) +
          (v - GradedRing.projZeroRingHom BGrading v) by ring]
      exact add_mem ihu ihv
    · intro u v _ _ ihu ihv
      rw [map_mul]
      have hdecomp : u * v - GradedRing.projZeroRingHom BGrading u *
          GradedRing.projZeroRingHom BGrading v =
          (u - GradedRing.projZeroRingHom BGrading u) * v +
          GradedRing.projZeroRingHom BGrading u *
            (v - GradedRing.projZeroRingHom BGrading v) := by ring
      rw [hdecomp]
      exact add_mem (Ideal.mul_mem_right _ _ ihu) (Ideal.mul_mem_left _ _ ihv)
  have hx0 : GradedRing.projZeroRingHom BGrading x = 0 := by
    rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
    exact hx
  rwa [hx0, sub_zero] at hsub

lemma iSup_coverGenX_eq_top :
    ⨆ i : Fin 3, Proj.basicOpen BGrading (coverGenX i) = ⊤ :=
  iSup_basicOpen_eq_top_of_radical BGrading coverGenX irrelevant_B_le_radical

abbrev YScheme : Scheme.{0} := Proj AGrading
abbrev XScheme : Scheme.{0} := Proj BGrading

abbrev coverXOpen : XScheme.OpenCover where
  I₀ := Fin 3
  X i := Spec (.of (Away BGrading (coverGenX i)))
  f i := Proj.awayι BGrading (coverGenX i) (coverGenX_mem i) Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (iSup_coverGenX_eq_top.ge (Set.mem_univ x))
    rw [← Proj.opensRange_awayι BGrading (coverGenX i) (coverGenX_mem i) Nat.zero_lt_one] at hi
    rcases hi with ⟨y, hy⟩
    exact ⟨i, y, hy⟩

def qMap : YScheme ⟶ Spec (CommRingCat.of R0) :=
  Proj.toSpecZero AGrading ≫ Spec.map (CommRingCat.ofHom AZeroEquiv.symm.toRingHom)

def pMap : XScheme ⟶ Spec (CommRingCat.of R0) :=
  Proj.toSpecZero BGrading ≫ Spec.map (CommRingCat.ofHom BZeroEquiv.symm.toRingHom)

instance : IsProper qMap := by
  unfold qMap
  have : IsIso (Spec.map (CommRingCat.ofHom AZeroEquiv.symm.toRingHom)) :=
    (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso AZeroEquiv.symm).op).isIso_hom
  infer_instance

instance : IsProper pMap := by
  unfold pMap
  have : IsIso (Spec.map (CommRingCat.ofHom BZeroEquiv.symm.toRingHom)) :=
    (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso BZeroEquiv.symm).op).isIso_hom
  infer_instance

def vChart : ∀ i : Fin 3, coverXOpen.X i ⟶ YScheme
  | (0 : Fin 3) => Spec.map (CommRingCat.ofHom r0Hom) ≫ Proj.awayι AGrading X X_mem Nat.zero_lt_one
  | (1 : Fin 3) => Spec.map (CommRingCat.ofHom r1Hom) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one
  | (2 : Fin 3) => Spec.map (CommRingCat.ofHom r2Hom) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one

private lemma vChart_compat_12 (gi gj : BRing) (hgi : gi ∈ BGrading 1) (hgj : gj ∈ BGrading 1)
    (hgi0 : gi ≠ 0) (hgj0 : gj ≠ 0)
    (ri : Away AGrading Z →+* Away BGrading gi)
    (rj : Away AGrading Z →+* Away BGrading gj)
    (hri : ∀ z, awayBToFrac gi hgi0 (ri z) = awayAToFrac Z Z_ne_zero z)
    (hrj : ∀ z, awayBToFrac gj hgj0 (rj z) = awayAToFrac Z Z_ne_zero z) :
    Spec.map (CommRingCat.ofHom (awayMap BGrading hgj rfl)) ≫
      (Spec.map (CommRingCat.ofHom ri) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one) =
    Spec.map (CommRingCat.ofHom (awayMap BGrading hgi (mul_comm _ _))) ≫
      (Spec.map (CommRingCat.ofHom rj) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one) := by
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (· ≫ _) (congrArg Spec.map ?_)
  apply CommRingCat.hom_ext
  refine RingHom.ext fun z => ?_
  apply awayBToFrac_injective (mul_ne_zero hgi0 hgj0) (SetLike.mul_mem_graded hgi hgj)
  change awayBToFrac _ _ (awayMap BGrading hgj rfl (ri z)) =
    awayBToFrac _ _ (awayMap BGrading hgi (mul_comm _ _) (rj z))
  rw [awayBToFrac_awayMap hgi0 _ hgi hgj rfl, awayBToFrac_awayMap hgj0 _ hgj hgi (mul_comm _ _),
      hri, hrj]

private lemma exists_awayB_cast {a b : BRing} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
    (u : Away BGrading b) :
    ∃ v : Away BGrading a, awayBToFrac a ha v = awayBToFrac b hb u := by
  subst h; exact ⟨u, rfl⟩

private lemma exists_awayA_cast {a b : CubicRing} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
    (u : Away AGrading b) :
    ∃ v : Away AGrading a, awayAToFrac a ha v = awayAToFrac b hb u := by
  subst h; exact ⟨u, rfl⟩

private lemma specMap_awayMap_glue_abstract
    {A B : Type} [CommRing A] [CommRing B]
    {𝒜 : ℕ → AddSubgroup A} {ℬ : ℕ → AddSubgroup B} [GradedRing 𝒜] [GradedRing ℬ]
    {f0 f1 : A} (hf0 : f0 ∈ 𝒜 1) (hf1 : f1 ∈ 𝒜 1)
    {g0 gk : B} (hg0 : g0 ∈ ℬ 1) (hgk : gk ∈ ℬ 1)
    (r0 : Away 𝒜 f0 →+* Away ℬ g0)
    (rk : Away 𝒜 f1 →+* Away ℬ gk)
    (r0k : Away 𝒜 (f0 * f1) →+* Away ℬ (g0 * gk))
    (hL_ring : (awayMap ℬ hgk rfl).comp r0 = r0k.comp (awayMap 𝒜 hf1 rfl))
    (hR_ring : (awayMap ℬ hg0 (mul_comm _ _)).comp rk =
      r0k.comp (awayMap 𝒜 hf0 (mul_comm f0 f1))) :
    Spec.map (CommRingCat.ofHom (awayMap ℬ hgk rfl)) ≫
      (Spec.map (CommRingCat.ofHom r0) ≫ Proj.awayι 𝒜 f0 hf0 Nat.zero_lt_one) =
    Spec.map (CommRingCat.ofHom (awayMap ℬ hg0 (mul_comm _ _))) ≫
      (Spec.map (CommRingCat.ofHom rk) ≫ Proj.awayι 𝒜 f1 hf1 Nat.zero_lt_one) := by
  have hL : Spec.map (CommRingCat.ofHom (awayMap ℬ hgk rfl)) ≫
      (Spec.map (CommRingCat.ofHom r0) ≫ Proj.awayι 𝒜 f0 hf0 Nat.zero_lt_one) =
      Spec.map (CommRingCat.ofHom r0k) ≫
        Proj.awayι 𝒜 (f0 * f1) (SetLike.mul_mem_graded hf0 hf1) (by omega) := by
    rw [← Proj.SpecMap_awayMap_awayι 𝒜 hf0 Nat.zero_lt_one hf1 rfl,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hL_ring]
  have hR : Spec.map (CommRingCat.ofHom (awayMap ℬ hg0 (mul_comm _ _))) ≫
      (Spec.map (CommRingCat.ofHom rk) ≫ Proj.awayι 𝒜 f1 hf1 Nat.zero_lt_one) =
      Spec.map (CommRingCat.ofHom r0k) ≫
        Proj.awayι 𝒜 (f0 * f1) (SetLike.mul_mem_graded hf0 hf1) (by omega) := by
    rw [← Proj.SpecMap_awayMap_awayι 𝒜 hf1 Nat.zero_lt_one hf0 (mul_comm f0 f1),
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hR_ring]
  exact hL.trans hR.symm

private lemma vChart_compat_gen
    (f0 f1 : CubicRing) (hf0 : f0 ∈ AGrading 1) (hf1 : f1 ∈ AGrading 1)
    (hf0_ne : f0 ≠ 0) (hf1_ne : f1 ≠ 0)
    (g0 gk : BRing) (hg0 : g0 ∈ BGrading 1) (hgk : gk ∈ BGrading 1)
    (hg0_ne : g0 ≠ 0) (hgk_ne : gk ≠ 0)
    (r0 : Away AGrading f0 →+* Away BGrading g0)
    (rk : Away AGrading f1 →+* Away BGrading gk)
    (r0k : Away AGrading (f0 * f1) →+* Away BGrading (g0 * gk))
    (hr0 : ∀ z, awayBToFrac g0 hg0_ne (r0 z) = awayAToFrac f0 hf0_ne z)
    (hrk : ∀ z, awayBToFrac gk hgk_ne (rk z) = awayAToFrac f1 hf1_ne z)
    (hr0k : ∀ z, awayBToFrac (g0 * gk) (mul_ne_zero hg0_ne hgk_ne) (r0k z) =
      awayAToFrac (f0 * f1) (mul_ne_zero hf0_ne hf1_ne) z) :
    Spec.map (CommRingCat.ofHom (awayMap BGrading hgk rfl)) ≫
      (Spec.map (CommRingCat.ofHom r0) ≫ Proj.awayι AGrading f0 hf0 Nat.zero_lt_one) =
    Spec.map (CommRingCat.ofHom (awayMap BGrading hg0 (mul_comm _ _))) ≫
      (Spec.map (CommRingCat.ofHom rk) ≫ Proj.awayι AGrading f1 hf1 Nat.zero_lt_one) := by
  refine specMap_awayMap_glue_abstract hf0 hf1 hg0 hgk r0 rk r0k ?_ ?_
  · refine RingHom.ext fun z => ?_
    apply awayBToFrac_injective (mul_ne_zero hg0_ne hgk_ne) (SetLike.mul_mem_graded hg0 hgk)
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [awayBToFrac_awayMap hg0_ne _ hg0 hgk rfl, hr0, hr0k,
        awayAToFrac_awayMap hf0_ne (mul_ne_zero hf0_ne hf1_ne) hf0 hf1 rfl]
  · refine RingHom.ext fun z => ?_
    apply awayBToFrac_injective (mul_ne_zero hg0_ne hgk_ne) (SetLike.mul_mem_graded hg0 hgk)
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [awayBToFrac_awayMap hgk_ne _ hgk hg0 (mul_comm _ _), hrk, hr0k,
        awayAToFrac_awayMap hf1_ne (mul_ne_zero hf0_ne hf1_ne) hf1 hf0 (mul_comm f0 f1)]

private lemma vChart_compat_swap
    (f0 f1 : CubicRing) (hf0 : f0 ∈ AGrading 1) (hf1 : f1 ∈ AGrading 1)
    (hf0_ne : f0 ≠ 0) (hf1_ne : f1 ≠ 0)
    (g0 gk : BRing) (hg0 : g0 ∈ BGrading 1) (hgk : gk ∈ BGrading 1)
    (hg0_ne : g0 ≠ 0) (hgk_ne : gk ≠ 0)
    (r0 : Away AGrading f0 →+* Away BGrading g0)
    (rk : Away AGrading f1 →+* Away BGrading gk)
    (r0k : Away AGrading (f0 * f1) →+* Away BGrading (g0 * gk))
    (hr0 : ∀ z, awayBToFrac g0 hg0_ne (r0 z) = awayAToFrac f0 hf0_ne z)
    (hrk : ∀ z, awayBToFrac gk hgk_ne (rk z) = awayAToFrac f1 hf1_ne z)
    (hr0k : ∀ z, awayBToFrac (g0 * gk) (mul_ne_zero hg0_ne hgk_ne) (r0k z) =
      awayAToFrac (f0 * f1) (mul_ne_zero hf0_ne hf1_ne) z) :
    Spec.map (CommRingCat.ofHom (awayMap BGrading hg0 rfl)) ≫
      (Spec.map (CommRingCat.ofHom rk) ≫ Proj.awayι AGrading f1 hf1 Nat.zero_lt_one) =
    Spec.map (CommRingCat.ofHom (awayMap BGrading hgk (mul_comm _ _))) ≫
      (Spec.map (CommRingCat.ofHom r0) ≫ Proj.awayι AGrading f0 hf0 Nat.zero_lt_one) := by
  let rk0 : Away AGrading (f1 * f0) →+* Away BGrading (gk * g0) :=
    liftFracHom (awayAToFrac (f1 * f0) (mul_ne_zero hf1_ne hf0_ne))
      (awayBToFrac (gk * g0) (mul_ne_zero hgk_ne hg0_ne))
      (awayBToFrac_injective (mul_ne_zero hgk_ne hg0_ne) (SetLike.mul_mem_graded hgk hg0))
      (fun z => by
        obtain ⟨z', hz'⟩ := exists_awayA_cast (mul_comm f0 f1) (mul_ne_zero hf0_ne hf1_ne)
          (mul_ne_zero hf1_ne hf0_ne) z
        obtain ⟨w, hw⟩ := exists_awayB_cast (mul_comm gk g0) (mul_ne_zero hgk_ne hg0_ne)
          (mul_ne_zero hg0_ne hgk_ne) (r0k z')
        exact ⟨w, hw.trans ((hr0k z').trans hz')⟩)
  exact vChart_compat_gen f1 f0 hf1 hf0 hf1_ne hf0_ne gk g0 hgk hg0 hgk_ne hg0_ne rk r0 rk0
    hrk hr0 (fun z => liftFracHom_spec _ _ _ _ z)

lemma vChart_compat (i j : Fin 3) :
    pullback.fst (coverXOpen.f i) (coverXOpen.f j) ≫ vChart i =
      pullback.snd (coverXOpen.f i) (coverXOpen.f j) ≫ vChart j := by
  dsimp only [coverXOpen]
  let hpb := Proj.pullbackAwayιIso BGrading (coverGenX_mem i) Nat.zero_lt_one
    (coverGenX_mem j) Nat.zero_lt_one (x := coverGenX i * coverGenX j) rfl
  rw [← cancel_epi hpb.inv]
  have hfst : hpb.inv ≫
      pullback.fst (Proj.awayι BGrading (coverGenX i) (coverGenX_mem i) Nat.zero_lt_one)
        (Proj.awayι BGrading (coverGenX j) (coverGenX_mem j) Nat.zero_lt_one) =
      Spec.map (CommRingCat.ofHom (awayMap BGrading (coverGenX_mem j) rfl)) :=
    Proj.pullbackAwayιIso_inv_fst BGrading (coverGenX_mem i) Nat.zero_lt_one
      (coverGenX_mem j) Nat.zero_lt_one rfl
  have hsnd : hpb.inv ≫
      pullback.snd (Proj.awayι BGrading (coverGenX i) (coverGenX_mem i) Nat.zero_lt_one)
        (Proj.awayι BGrading (coverGenX j) (coverGenX_mem j) Nat.zero_lt_one) =
      Spec.map (CommRingCat.ofHom (awayMap BGrading (coverGenX_mem i) (mul_comm _ _))) :=
    Proj.pullbackAwayιIso_inv_snd BGrading (coverGenX_mem i) Nat.zero_lt_one
      (coverGenX_mem j) Nat.zero_lt_one rfl
  rw [← Category.assoc, hfst, ← Category.assoc, hsnd]
  fin_cases i <;> fin_cases j
  · rfl
  · exact vChart_compat_gen X Z X_mem Z_mem X_ne_zero Z_ne_zero bX2 bXZ bX2_mem bXZ_mem
      bX2_ne_zero bXZ_ne_zero r0Hom r1Hom r01Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
      (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_gen X Z X_mem Z_mem X_ne_zero Z_ne_zero bX2 bTZ2 bX2_mem bTZ2_mem
      bX2_ne_zero bTZ2_ne_zero r0Hom r2Hom r02Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
      (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_swap X Z X_mem Z_mem X_ne_zero Z_ne_zero bX2 bXZ bX2_mem bXZ_mem
      bX2_ne_zero bXZ_ne_zero r0Hom r1Hom r01Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
      (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_12 bXZ bXZ bXZ_mem bXZ_mem bXZ_ne_zero bXZ_ne_zero r1Hom r1Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_12 bXZ bTZ2 bXZ_mem bTZ2_mem bXZ_ne_zero bTZ2_ne_zero r1Hom r2Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_swap X Z X_mem Z_mem X_ne_zero Z_ne_zero bX2 bTZ2 bX2_mem bTZ2_mem
      bX2_ne_zero bTZ2_ne_zero r0Hom r2Hom r02Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
      (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_12 bTZ2 bXZ bTZ2_mem bXZ_mem bTZ2_ne_zero bXZ_ne_zero r2Hom r1Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)
  · exact vChart_compat_12 bTZ2 bTZ2 bTZ2_mem bTZ2_mem bTZ2_ne_zero bTZ2_ne_zero r2Hom r2Hom
      (fun z => liftFracHom_spec _ _ _ _ z) (fun z => liftFracHom_spec _ _ _ _ z)

def vMap : XScheme ⟶ YScheme :=
  coverXOpen.glueMorphisms vChart vChart_compat

lemma vMap_comp_qMap : vMap ≫ qMap = pMap := by
  refine coverXOpen.hom_ext _ _ fun (i : Fin 3) => ?_
  rw [← Category.assoc, vMap, coverXOpen.ι_glueMorphisms]
  unfold qMap pMap
  change vChart i ≫ (Proj.toSpecZero AGrading ≫ _) =
    Proj.awayι BGrading (coverGenX i) (coverGenX_mem i) Nat.zero_lt_one ≫
      (Proj.toSpecZero BGrading ≫ _)
  rw [← Category.assoc (Proj.awayι BGrading _ _ _), Proj.awayι_toSpecZero, ← Spec.map_comp]
  fin_cases i
  · dsimp [vChart, coverGenX]
    rw [Category.assoc, ← Category.assoc (Proj.awayι AGrading X _ _), Proj.awayι_toSpecZero,
        ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext; refine RingHom.ext fun r => ?_
    apply awayBToFrac_injective bX2_ne_zero bX2_mem
    change awayBToFrac bX2 bX2_ne_zero (r0Hom (fromZeroRingHom AGrading _ (AZeroEquiv.symm r))) =
      awayBToFrac bX2 bX2_ne_zero (fromZeroRingHom BGrading _ (BZeroEquiv.symm r))
    rw [r0Hom, liftFracHom_spec, awayAToFrac_fromZero X_ne_zero X_mem,
        awayBToFrac_fromZero bX2_ne_zero bX2_mem]
    have h := BZeroEquivA.apply_symm_apply (AZeroEquiv.symm r)
    exact congrArg (algebraMap CubicRing FracA) (congrArg (fun z : AGrading 0 => z.1) h).symm
  · dsimp [vChart, coverGenX]
    rw [Category.assoc, ← Category.assoc (Proj.awayι AGrading Z _ _), Proj.awayι_toSpecZero,
        ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext; refine RingHom.ext fun r => ?_
    apply awayBToFrac_injective bXZ_ne_zero bXZ_mem
    change awayBToFrac bXZ bXZ_ne_zero (r1Hom (fromZeroRingHom AGrading _ (AZeroEquiv.symm r))) =
      awayBToFrac bXZ bXZ_ne_zero (fromZeroRingHom BGrading _ (BZeroEquiv.symm r))
    rw [r1Hom, liftFracHom_spec, awayAToFrac_fromZero Z_ne_zero Z_mem,
        awayBToFrac_fromZero bXZ_ne_zero bXZ_mem]
    have h := BZeroEquivA.apply_symm_apply (AZeroEquiv.symm r)
    exact congrArg (algebraMap CubicRing FracA) (congrArg (fun z : AGrading 0 => z.1) h).symm
  · dsimp [vChart, coverGenX]
    rw [Category.assoc, ← Category.assoc (Proj.awayι AGrading Z _ _), Proj.awayι_toSpecZero,
        ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext; refine RingHom.ext fun r => ?_
    apply awayBToFrac_injective bTZ2_ne_zero bTZ2_mem
    change awayBToFrac bTZ2 bTZ2_ne_zero (r2Hom (fromZeroRingHom AGrading _ (AZeroEquiv.symm r))) =
      awayBToFrac bTZ2 bTZ2_ne_zero (fromZeroRingHom BGrading _ (BZeroEquiv.symm r))
    rw [r2Hom, liftFracHom_spec, awayAToFrac_fromZero Z_ne_zero Z_mem,
        awayBToFrac_fromZero bTZ2_ne_zero bTZ2_mem]
    have h := BZeroEquivA.apply_symm_apply (AZeroEquiv.symm r)
    exact congrArg (algebraMap CubicRing FracA) (congrArg (fun z : AGrading 0 => z.1) h).symm

instance : IsProper vMap := by
  have hcomp : IsProper (vMap ≫ qMap) := vMap_comp_qMap ▸ inferInstance
  exact IsProper.of_comp (f := vMap) (g := qMap)

/-! ### Flatness of `qMap` and `vMap ≫ qMap` over `𝔸¹_ℚ = Spec ℚ[t]` -/

def coverGenY : Fin 2 → CubicRing := ![X, Z]

lemma coverGenY_mem (i : Fin 2) : coverGenY i ∈ AGrading 1 := by
  fin_cases i
  · exact X_mem
  · exact Z_mem

lemma coverGenY_ne_zero (i : Fin 2) : coverGenY i ≠ 0 := by
  fin_cases i
  · exact X_ne_zero
  · exact Z_ne_zero

lemma iSup_coverGenY_eq_top :
    ⨆ i : Fin 2, Proj.basicOpen AGrading (coverGenY i) = ⊤ := by
  refine iSup_basicOpen_eq_top_of_radical AGrading coverGenY ?_
  set I := Ideal.span (Set.range coverGenY)
  have h0 : X ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h1 : Z ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hY_rad : Y ∈ I.radical := ⟨3, by
    rw [Y_cube]
    exact neg_mem (add_mem (Ideal.pow_mem_of_mem I h0 3 (by omega))
      (Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I h1 3 (by omega))))⟩
  intro x hx
  change x ∈ HomogeneousIdeal.irrelevant AGrading at hx
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
  have hsub : x - GradedRing.projZeroRingHom AGrading x ∈ I.radical := by
    have hmem : x ∈ Algebra.adjoin (AGrading 0) ({X, Y, Z} : Set CubicRing) := by
      rw [adjoin_XYZ_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · intro g hg
      have hg1 : g ∈ AGrading 1 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · exact X_mem
        · exact Y_mem
        · exact Z_mem
      have hg0 : GradedRing.projZeroRingHom AGrading g = 0 := by
        rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_ne AGrading hg1 (by decide : 1 ≠ 0)
      rw [hg0, sub_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact Ideal.le_radical h0
      · exact hY_rad
      · exact Ideal.le_radical h1
    · intro c
      have hc0 : GradedRing.projZeroRingHom AGrading (algebraMap (AGrading 0) CubicRing c) =
          algebraMap (AGrading 0) CubicRing c := by
        rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_same AGrading c.2
      rw [hc0, sub_self]; exact zero_mem _
    · intro u v _ _ ihu ihv
      rw [map_add, show u + v - (GradedRing.projZeroRingHom AGrading u +
          GradedRing.projZeroRingHom AGrading v) =
          (u - GradedRing.projZeroRingHom AGrading u) +
          (v - GradedRing.projZeroRingHom AGrading v) by ring]
      exact add_mem ihu ihv
    · intro u v _ _ ihu ihv
      rw [map_mul]
      have hdecomp : u * v - GradedRing.projZeroRingHom AGrading u *
          GradedRing.projZeroRingHom AGrading v =
          (u - GradedRing.projZeroRingHom AGrading u) * v +
          GradedRing.projZeroRingHom AGrading u *
            (v - GradedRing.projZeroRingHom AGrading v) := by ring
      rw [hdecomp]
      exact add_mem (Ideal.mul_mem_right _ _ ihu) (Ideal.mul_mem_left _ _ ihv)
  have hx0 : GradedRing.projZeroRingHom AGrading x = 0 := by
    rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply]
    exact hx
  rwa [hx0, sub_zero] at hsub

def coverYOpen : YScheme.OpenCover where
  I₀ := Fin 2
  X i := Spec (.of (Away AGrading (coverGenY i)))
  f i := Proj.awayι AGrading (coverGenY i) (coverGenY_mem i) Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (iSup_coverGenY_eq_top.ge (Set.mem_univ x))
    rw [← Proj.opensRange_awayι AGrading (coverGenY i) (coverGenY_mem i) Nat.zero_lt_one] at hi
    rcases hi with ⟨y, hy⟩
    exact ⟨i, y, hy⟩

private lemma flat_ringHom_of_injective_domain {S : Type} [CommRing S] [IsDomain S]
    (f : R0 →+* S) (hf : Function.Injective f) : f.Flat := by
  rw [RingHom.Flat]
  let _ : Algebra R0 S := f.toAlgebra
  have htf : Module.IsTorsionFree R0 S := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r s hrs
    rw [Algebra.smul_def, mul_eq_zero] at hrs
    rcases hrs with hr | hs
    · exact Or.inl (hf (hr.trans (map_zero f).symm))
    · exact Or.inr hs
  infer_instance

instance : Flat qMap := by
  have : ∀ i : coverYOpen.I₀, IsAffine (coverYOpen.X i) :=
    fun i => by dsimp [coverYOpen]; infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Flat) coverYOpen fun i => ?_
  have hFlat : Flat (coverYOpen.f i ≫ qMap) := by
    dsimp [qMap, coverYOpen]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, Flat.SpecMap_iff]
    change ((fromZeroRingHom AGrading (Submonoid.powers (coverGenY i))).comp
      AZeroEquiv.symm.toRingHom).Flat
    have : IsDomain (Away AGrading (coverGenY i)) :=
      Function.Injective.isDomain (awayAToFrac (coverGenY i) (coverGenY_ne_zero i))
        (awayAToFrac_injective (coverGenY_ne_zero i) (coverGenY_mem i))
    refine flat_ringHom_of_injective_domain _ fun r s hrs => ?_
    have h1 := congrArg (awayAToFrac (coverGenY i) (coverGenY_ne_zero i)) hrs
    simp only [RingHom.comp_apply,
      awayAToFrac_fromZero (coverGenY_ne_zero i) (coverGenY_mem i)] at h1
    have h2 : (AZeroEquiv.symm r : CubicRing) = (AZeroEquiv.symm s : CubicRing) :=
      IsFractionRing.injective CubicRing FracA h1
    exact AZeroEquiv.symm.injective (Subtype.ext h2)
  exact (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hFlat

instance : Flat pMap := by
  have : ∀ i : coverXOpen.I₀, IsAffine (coverXOpen.X i) :=
    fun i => by dsimp [coverXOpen]; infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Flat) coverXOpen fun i => ?_
  have hFlat : Flat (coverXOpen.f i ≫ pMap) := by
    dsimp [pMap, coverXOpen]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, Flat.SpecMap_iff]
    change ((fromZeroRingHom BGrading (Submonoid.powers (coverGenX i))).comp
      BZeroEquiv.symm.toRingHom).Flat
    have : IsDomain (Away BGrading (coverGenX i)) :=
      Function.Injective.isDomain (awayBToFrac (coverGenX i) (coverGenX_ne_zero i))
        (awayBToFrac_injective (coverGenX_ne_zero i) (coverGenX_mem i))
    refine flat_ringHom_of_injective_domain _ fun r s hrs => ?_
    have h1 := congrArg (awayBToFrac (coverGenX i) (coverGenX_ne_zero i)) hrs
    simp only [RingHom.comp_apply,
      awayBToFrac_fromZero (coverGenX_ne_zero i) (coverGenX_mem i)] at h1
    have h2 : ((BZeroEquiv.symm r : BRing) : CubicRing) =
        ((BZeroEquiv.symm s : BRing) : CubicRing) :=
      IsFractionRing.injective CubicRing FracA h1
    exact BZeroEquiv.symm.injective (Subtype.ext (Subtype.ext h2))
  exact (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hFlat

instance : Flat (vMap ≫ qMap) := vMap_comp_qMap ▸ inferInstance

/-! ### Birationality of `vMap` and preimage `vMap ⁻¹ᵁ D₊(Z)` -/

lemma dense_basicOpen_A {d : ℕ} {f : CubicRing} (hf : f ≠ 0) (hf_mem : f ∈ AGrading d)
    (hd : 0 < d) : Dense ((Proj.basicOpen AGrading f : YScheme.Opens) : Set YScheme) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨V, ⟨W, ⟨g, rfl⟩, rfl⟩, hgx, hgU⟩ :=
    (Proj.isBasis_basicOpen AGrading).exists_subset_of_mem_open hxU hU
  have hgx' : x ∈ ⨆ n : ℕ, Proj.basicOpen AGrading (GradedRing.proj AGrading n g) := by
    rw [← Proj.basicOpen_eq_iSup_proj]; exact hgx
  obtain ⟨n, hgn⟩ := TopologicalSpace.Opens.mem_iSup.mp hgx'
  set gn := GradedRing.proj AGrading n g
  have hgn_deg : gn ∈ AGrading n := (DirectSum.decompose AGrading g n).2
  have hgn0 : gn ≠ 0 := by
    intro h0
    have : x ∈ Proj.basicOpen AGrading (0 : CubicRing) := h0 ▸ hgn
    rw [Proj.basicOpen_zero] at this
    exact this
  have hfg0 : f * gn ≠ 0 := mul_ne_zero hf hgn0
  have hfg_deg : f * gn ∈ AGrading (d + n) := SetLike.mul_mem_graded hf_mem hgn_deg
  have : IsDomain (Away AGrading (f * gn)) :=
    Function.Injective.isDomain (awayAToFrac (f * gn) hfg0) (awayAToFrac_injective hfg0 hfg_deg)
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum (Away AGrading (f * gn))))
  let y : YScheme := Proj.awayι AGrading (f * gn) hfg_deg (by omega) q
  have hy : y ∈ Proj.basicOpen AGrading (f * gn) := by
    rw [← Proj.opensRange_awayι AGrading (f * gn) hfg_deg (by omega)]
    exact ⟨q, rfl⟩
  rw [Proj.basicOpen_mul] at hy
  have hy_g : y ∈ Proj.basicOpen AGrading g := by
    rw [Proj.basicOpen_eq_iSup_proj]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨n, hy.2⟩
  exact ⟨y, hgU hy_g, hy.1⟩

lemma dense_basicOpen_B {d : ℕ} {g : BRing} (hg : g ≠ 0) (hg_mem : g ∈ BGrading d)
    (hd : 0 < d) : Dense ((Proj.basicOpen BGrading g : XScheme.Opens) : Set XScheme) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨V, ⟨W, ⟨h, rfl⟩, rfl⟩, hhx, hhU⟩ :=
    (Proj.isBasis_basicOpen BGrading).exists_subset_of_mem_open hxU hU
  have hhx' : x ∈ ⨆ n : ℕ, Proj.basicOpen BGrading (GradedRing.proj BGrading n h) := by
    rw [← Proj.basicOpen_eq_iSup_proj]; exact hhx
  obtain ⟨n, hhn⟩ := TopologicalSpace.Opens.mem_iSup.mp hhx'
  set hn := GradedRing.proj BGrading n h
  have hhn_deg : hn ∈ BGrading n := (DirectSum.decompose BGrading h n).2
  have hhn0 : hn ≠ 0 := by
    intro h0
    have : x ∈ Proj.basicOpen BGrading (0 : BRing) := h0 ▸ hhn
    rw [Proj.basicOpen_zero] at this
    exact this
  have hgh0 : g * hn ≠ 0 := mul_ne_zero hg hhn0
  have hgh_deg : g * hn ∈ BGrading (d + n) := SetLike.mul_mem_graded hg_mem hhn_deg
  have : IsDomain (Away BGrading (g * hn)) :=
    Function.Injective.isDomain (awayBToFrac (g * hn) hgh0) (awayBToFrac_injective hgh0 hgh_deg)
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum (Away BGrading (g * hn))))
  let y : XScheme := Proj.awayι BGrading (g * hn) hgh_deg (by omega) q
  have hy : y ∈ Proj.basicOpen BGrading (g * hn) := by
    rw [← Proj.opensRange_awayι BGrading (g * hn) hgh_deg (by omega)]
    exact ⟨q, rfl⟩
  rw [Proj.basicOpen_mul] at hy
  have hy_h : y ∈ Proj.basicOpen BGrading h := by
    rw [Proj.basicOpen_eq_iSup_proj]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨n, hy.2⟩
  exact ⟨y, hhU hy_h, hy.1⟩

lemma vMap_birational : Scheme.BirationalOver vMap (𝟙 YScheme) := by
  let e : (Proj.basicOpen BGrading bX2).toScheme ≅ (Proj.basicOpen AGrading X).toScheme :=
    Proj.basicOpenIsoSpec BGrading bX2 bX2_mem Nat.zero_lt_one ≪≫
      Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso r0Equiv).op ≪≫
      (Proj.basicOpenIsoSpec AGrading X X_mem Nat.zero_lt_one).symm
  refine ⟨⟨Proj.basicOpen BGrading bX2, dense_basicOpen_B bX2_ne_zero bX2_mem Nat.zero_lt_one,
    Proj.basicOpen AGrading X, dense_basicOpen_A X_ne_zero X_mem Nat.zero_lt_one, e⟩, ?_⟩
  dsimp only [Scheme.PartialIso.IsOver]
  rw [Category.comp_id]
  have h0 := coverXOpen.ι_glueMorphisms vChart vChart_compat (0 : Fin 3)
  change Proj.awayι BGrading bX2 bX2_mem Nat.zero_lt_one ≫ vMap =
    Spec.map (CommRingCat.ofHom r0Hom) ≫ Proj.awayι AGrading X X_mem Nat.zero_lt_one at h0
  rw [Proj.awayι, Proj.awayι, Category.assoc, Iso.inv_comp_eq] at h0
  have hspec : (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso r0Equiv).op).hom =
      Spec.map (CommRingCat.ofHom r0Hom) := rfl
  simp only [e, Iso.trans_hom, Iso.symm_hom, hspec, Category.assoc]
  exact h0.symm

lemma vMap_preimage_basicOpen_Z :
    vMap ⁻¹ᵁ Proj.basicOpen AGrading Z =
      Proj.basicOpen BGrading bXZ ⊔ Proj.basicOpen BGrading bTZ2 := by
  apply le_antisymm
  · intro x hx
    have hcov : x ∈ ⨆ i : Fin 3, Proj.basicOpen BGrading (coverGenX i) := by
      rw [iSup_coverGenX_eq_top]; trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hcov with ⟨i, hi⟩
    fin_cases i
    · dsimp [coverGenX] at hi
      rw [← Proj.opensRange_awayι BGrading bX2 bX2_mem Nat.zero_lt_one] at hi
      rcases hi with ⟨y, rfl⟩
      have h0 := coverXOpen.ι_glueMorphisms vChart vChart_compat (0 : Fin 3)
      change Proj.awayι BGrading bX2 bX2_mem Nat.zero_lt_one ≫ vMap =
        Spec.map (CommRingCat.ofHom r0Hom) ≫ Proj.awayι AGrading X X_mem Nat.zero_lt_one at h0
      have hvx : (Spec.map (CommRingCat.ofHom r0Hom) ≫
          Proj.awayι AGrading X X_mem Nat.zero_lt_one) y ∈ Proj.basicOpen AGrading Z := by
        rw [← h0]; exact hx
      have hyZ : y ∈ Spec.map (CommRingCat.ofHom r0Hom) ⁻¹ᵁ
          (Proj.awayι AGrading X X_mem Nat.zero_lt_one ⁻¹ᵁ Proj.basicOpen AGrading Z) := hvx
      rw [Proj.awayι_preimage_basicOpen AGrading X_mem Nat.zero_lt_one Z_mem Nat.zero_lt_one] at hyZ
      have hElem : r0Hom (Away.isLocalizationElem X_mem Z_mem) =
          Away.isLocalizationElem bX2_mem bXZ_mem := by
        apply awayBToFrac_injective bX2_ne_zero bX2_mem
        rw [r0Hom, liftFracHom_spec, Away.isLocalizationElem, Away.isLocalizationElem,
            awayAToFrac_mk X_ne_zero X_mem, awayBToFrac_mk bX2_ne_zero bX2_mem,
            pow_one, pow_one, pow_one, pow_one]
        have hX : algebraMap CubicRing FracA X ≠ 0 :=
          fun h => X_ne_zero (IsFractionRing.injective CubicRing FracA (h.trans (map_zero _).symm))
        change _ = algebraMap CubicRing FracA (X * Z) / algebraMap CubicRing FracA (X ^ 2)
        rw [map_mul, map_pow, pow_two, mul_div_mul_left _ _ hX]
      have hyB : y ∈ Proj.awayι BGrading bX2 bX2_mem Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen BGrading bXZ := by
        rw [Proj.awayι_preimage_basicOpen BGrading bX2_mem Nat.zero_lt_one bXZ_mem Nat.zero_lt_one,
            ← hElem]
        exact hyZ
      exact Or.inl hyB
    · exact Or.inl hi
    · exact Or.inr hi
  · refine sup_le ?_ ?_
    · intro x hx
      rw [← Proj.opensRange_awayι BGrading bXZ bXZ_mem Nat.zero_lt_one] at hx
      rcases hx with ⟨y, rfl⟩
      have h1 := coverXOpen.ι_glueMorphisms vChart vChart_compat (1 : Fin 3)
      change Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one ≫ vMap =
        Spec.map (CommRingCat.ofHom r1Hom) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one at h1
      change (Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one ≫ vMap) y ∈
        Proj.basicOpen AGrading Z
      rw [h1, ← Proj.opensRange_awayι AGrading Z Z_mem Nat.zero_lt_one]
      exact ⟨Spec.map (CommRingCat.ofHom r1Hom) y, rfl⟩
    · intro x hx
      rw [← Proj.opensRange_awayι BGrading bTZ2 bTZ2_mem Nat.zero_lt_one] at hx
      rcases hx with ⟨y, rfl⟩
      have h2 := coverXOpen.ι_glueMorphisms vChart vChart_compat (2 : Fin 3)
      change Proj.awayι BGrading bTZ2 bTZ2_mem Nat.zero_lt_one ≫ vMap =
        Spec.map (CommRingCat.ofHom r2Hom) ≫ Proj.awayι AGrading Z Z_mem Nat.zero_lt_one at h2
      change (Proj.awayι BGrading bTZ2 bTZ2_mem Nat.zero_lt_one ≫ vMap) y ∈
        Proj.basicOpen AGrading Z
      rw [h2, ← Proj.opensRange_awayι AGrading Z Z_mem Nat.zero_lt_one]
      exact ⟨Spec.map (CommRingCat.ofHom r2Hom) y, rfl⟩

end CubicRing

/-! ### Stage 3: Base-change obstruction at `s₀ = (t) ∈ 𝔸¹_ℚ`, `U = D₊(Z) ⊆ Y` -/

section Obstruction

open CubicRing

/-- `LPu = ℚ[u, u⁻¹]`. -/
abbrev LPu : Type := LaurentPolynomial ℚ
/-- `LPtu = ℚ[u, u⁻¹][t, t⁻¹]`. -/
abbrev LPtu : Type := LaurentPolynomial LPu

def uT (n : ℤ) : LPu := LaurentPolynomial.T n
def tT (n : ℤ) : LPtu := LaurentPolynomial.T n

/-- `L3 = ℚ[T, T⁻¹][v'] / (v'³ + 1)`, realized as a rank-3 free module over `ℚ[T, T⁻¹]`. -/
structure L3 : Type where
  c0 : LPu
  c1 : LPu
  c2 : LPu

namespace L3

lemma ext {a b : L3} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

instance : Zero L3 := ⟨⟨0, 0, 0⟩⟩
instance : One L3 := ⟨⟨1, 0, 0⟩⟩
instance : Add L3 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg L3 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub L3 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul L3 :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 - (a.c1 * b.c2 + a.c2 * b.c1),
     a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c2,
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : SMul ℕ L3 := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : SMul ℤ L3 := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : NatCast L3 := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast L3 := ⟨fun n => ⟨n, 0, 0⟩⟩

@[simp] lemma zero_c0 : (0 : L3).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : L3).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : L3).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : L3).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : L3).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : L3).c2 = 0 := rfl
@[simp] lemma add_c0 (a b : L3) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : L3) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : L3) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma neg_c0 (a : L3) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : L3) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : L3) : (-a).c2 = -a.c2 := rfl
@[simp] lemma sub_c0 (a b : L3) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : L3) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : L3) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma mul_c0 (a b : L3) : (a * b).c0 = a.c0 * b.c0 - (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] lemma mul_c1 (a b : L3) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c2 := rfl
@[simp] lemma mul_c2 (a b : L3) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma nsmul_c0 (n : ℕ) (a : L3) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma nsmul_c1 (n : ℕ) (a : L3) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma nsmul_c2 (n : ℕ) (a : L3) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma zsmul_c0 (n : ℤ) (a : L3) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma zsmul_c1 (n : ℤ) (a : L3) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma zsmul_c2 (n : ℤ) (a : L3) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : L3).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : L3).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : L3).c2 = 0 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : (n : L3).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : (n : L3).c1 = 0 := rfl
@[simp] lemma intCast_c2 (n : ℤ) : (n : L3).c2 = 0 := rfl

instance : CommRing L3 where
  add_assoc _ _ _ := L3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := L3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := L3.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := L3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := L3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := L3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n a := n • a
  nsmul_zero _ := L3.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := L3.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' _ := L3.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := L3.ext (by simp [add_smul]) (by simp [add_smul]) (by simp [add_smul])
  zsmul_neg' _ _ := L3.ext (by simp [add_smul]; ring) (by simp [add_smul]; ring)
    (by simp [add_smul]; ring)
  mul_assoc _ _ _ := L3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul _ := L3.ext (by simp) (by simp) (by simp)
  mul_one _ := L3.ext (by simp) (by simp) (by simp)
  left_distrib _ _ _ := L3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib _ _ _ := L3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul _ := L3.ext (by simp) (by simp) (by simp)
  mul_zero _ := L3.ext (by simp) (by simp) (by simp)
  mul_comm _ _ := L3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  natCast_zero := L3.ext (by simp) rfl rfl
  natCast_succ _ := L3.ext (by simp) (by simp) (by simp)
  intCast_ofNat _ := L3.ext (by simp) rfl rfl
  intCast_negSucc _ := L3.ext (by simp [Int.negSucc_eq]) (by simp) (by simp)

def ofLPu : LPu →+* L3 where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := L3.ext (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' _ _ := L3.ext rfl (by simp) (by simp)

def ofQ : ℚ →+* L3 := ofLPu.comp LaurentPolynomial.C

end L3

/-- `LL3 = ℚ[u, u⁻¹][t, t⁻¹][v] / (v³ + u³ + 1)`. -/
def pLL : LPtu := LaurentPolynomial.C (-(uT 3 + 1))

structure LL3 : Type where
  c0 : LPtu
  c1 : LPtu
  c2 : LPtu

namespace LL3

lemma ext {a b : LL3} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

instance : Zero LL3 := ⟨⟨0, 0, 0⟩⟩
instance : One LL3 := ⟨⟨1, 0, 0⟩⟩
instance : Add LL3 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg LL3 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub LL3 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul LL3 :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 + pLL * (a.c1 * b.c2 + a.c2 * b.c1),
     a.c0 * b.c1 + a.c1 * b.c0 + pLL * (a.c2 * b.c2),
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : SMul ℕ LL3 := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : SMul ℤ LL3 := ⟨fun n a => ⟨n • a.c0, n • a.c1, n • a.c2⟩⟩
instance : NatCast LL3 := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast LL3 := ⟨fun n => ⟨n, 0, 0⟩⟩

@[simp] lemma zero_c0 : (0 : LL3).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : LL3).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : LL3).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : LL3).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : LL3).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : LL3).c2 = 0 := rfl
@[simp] lemma add_c0 (a b : LL3) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : LL3) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : LL3) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma neg_c0 (a : LL3) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : LL3) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : LL3) : (-a).c2 = -a.c2 := rfl
@[simp] lemma sub_c0 (a b : LL3) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : LL3) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : LL3) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma mul_c0 (a b : LL3) :
    (a * b).c0 = a.c0 * b.c0 + pLL * (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] lemma mul_c1 (a b : LL3) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + pLL * (a.c2 * b.c2) := rfl
@[simp] lemma mul_c2 (a b : LL3) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma nsmul_c0 (n : ℕ) (a : LL3) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma nsmul_c1 (n : ℕ) (a : LL3) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma nsmul_c2 (n : ℕ) (a : LL3) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma zsmul_c0 (n : ℤ) (a : LL3) : (n • a).c0 = n • a.c0 := rfl
@[simp] lemma zsmul_c1 (n : ℤ) (a : LL3) : (n • a).c1 = n • a.c1 := rfl
@[simp] lemma zsmul_c2 (n : ℤ) (a : LL3) : (n • a).c2 = n • a.c2 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : LL3).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : LL3).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : LL3).c2 = 0 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : (n : LL3).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : (n : LL3).c1 = 0 := rfl
@[simp] lemma intCast_c2 (n : ℤ) : (n : LL3).c2 = 0 := rfl

instance : CommRing LL3 where
  add_assoc _ _ _ := LL3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := LL3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := LL3.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := LL3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := LL3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := LL3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n a := n • a
  nsmul_zero _ := LL3.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := LL3.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' _ := LL3.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := LL3.ext (by simp [add_smul]) (by simp [add_smul]) (by simp [add_smul])
  zsmul_neg' _ _ := LL3.ext (by simp [add_smul]; ring) (by simp [add_smul]; ring)
    (by simp [add_smul]; ring)
  mul_assoc _ _ _ := LL3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul _ := LL3.ext (by simp) (by simp) (by simp)
  mul_one _ := LL3.ext (by simp) (by simp) (by simp)
  left_distrib _ _ _ := LL3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib _ _ _ := LL3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul _ := LL3.ext (by simp) (by simp) (by simp)
  mul_zero _ := LL3.ext (by simp) (by simp) (by simp)
  mul_comm _ _ := LL3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  natCast_zero := LL3.ext (by simp) rfl rfl
  natCast_succ _ := LL3.ext (by simp) (by simp) (by simp)
  intCast_ofNat _ := LL3.ext (by simp) rfl rfl
  intCast_negSucc _ := LL3.ext (by simp [Int.negSucc_eq]) (by simp) (by simp)

def ofLPtu : LPtu →+* LL3 where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := LL3.ext (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' _ _ := LL3.ext rfl (by simp) (by simp)

end LL3

/-! ### Ring homomorphisms `r2ToLPu`, `r2ToLPtu`, `phi1A`, `psiA` -/

lemma uT_mul (a b : ℤ) : uT a * uT b = uT (a + b) := (LaurentPolynomial.T_add a b).symm
lemma tT_mul (a b : ℤ) : tT a * tT b = tT (a + b) := (LaurentPolynomial.T_add a b).symm

def r2ToLPu : R2 →+* LPu :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (Polynomial.evalRingHom (0 : ℚ)))
    (fun i => if i = 0 then uT 1 else 1)

def r0ToLPtu : R0 →+* LPtu :=
  (Polynomial.toLaurent (R := LPu)).comp (Polynomial.mapRingHom LaurentPolynomial.C)

def r2ToLPtu : R2 →+* LPtu :=
  MvPolynomial.eval₂Hom r0ToLPtu (fun i => if i = 0 then tT 1 * LaurentPolynomial.C (uT 1) else 1)

lemma r0ToLPtu_X : r0ToLPtu Polynomial.X = tT 1 := by
  simp [r0ToLPtu, tT]

lemma r2ToLPu_cubicP : r2ToLPu cubicP = -(uT 3) := by
  have h3 : (uT 1) ^ 3 = uT 3 := by
    rw [uT, LaurentPolynomial.T_pow]; norm_num; rfl
  simp [cubicP, varX, varZ, varT, r2ToLPu, h3]

lemma r2ToLPtu_cubicP : r2ToLPtu cubicP = tT 3 * pLL := by
  have ht3 : (tT 1) ^ 3 = tT 3 := by
    rw [tT, LaurentPolynomial.T_pow]; norm_num; rfl
  have hu3 : (uT 1) ^ 3 = uT 3 := by
    rw [uT, LaurentPolynomial.T_pow]; norm_num; rfl
  have h0 : r2ToLPtu varX = tT 1 * LaurentPolynomial.C (uT 1) := by
    simp [r2ToLPtu, varX]
  have h1 : r2ToLPtu varZ = 1 := by
    simp [r2ToLPtu, varZ]
  have h2 : r2ToLPtu varT = tT 1 := by
    simp [r2ToLPtu, varT, r0ToLPtu_X]
  rw [cubicP, map_neg, map_add, map_mul, map_pow, map_pow, map_pow, h0, h1, h2,
      one_pow, mul_one, mul_pow, ht3, ← map_pow, hu3, pLL, map_neg, map_add, map_one]
  ring

def phi1A : CubicRing →+* L3 where
  toFun a := ⟨r2ToLPu a.c0, r2ToLPu a.c1 * uT 1, r2ToLPu a.c2 * uT 2⟩
  map_one' := L3.ext (by simp) (by simp) (by simp)
  map_zero' := L3.ext (by simp) (by simp) (by simp)
  map_add' a b := L3.ext (by simp) (by simp; ring) (by simp; ring)
  map_mul' a b := by
    have h11 : uT 1 * uT 1 = uT 2 := by rw [uT_mul]; norm_num
    have h12 : uT 1 * uT 2 = uT 3 := by rw [uT_mul]; norm_num
    have h22 : uT 2 * uT 2 = uT 3 * uT 1 := by rw [uT_mul, uT_mul]; rfl
    refine L3.ext ?_ ?_ ?_
    · simp only [mul_c0, map_add, map_mul, r2ToLPu_cubicP, L3.mul_c0]
      calc r2ToLPu a.c0 * r2ToLPu b.c0 + -(uT 3) * (r2ToLPu a.c1 * r2ToLPu b.c2 +
            r2ToLPu a.c2 * r2ToLPu b.c1)
          = r2ToLPu a.c0 * r2ToLPu b.c0 -
              (r2ToLPu a.c1 * r2ToLPu b.c2 * (uT 1 * uT 2) +
                r2ToLPu a.c2 * r2ToLPu b.c1 * (uT 1 * uT 2)) := by rw [h12]; ring
        _ = _ := by ring
    · simp only [mul_c1, map_add, map_mul, r2ToLPu_cubicP, L3.mul_c1]
      calc (r2ToLPu a.c0 * r2ToLPu b.c1 + r2ToLPu a.c1 * r2ToLPu b.c0 +
            -(uT 3) * (r2ToLPu a.c2 * r2ToLPu b.c2)) * uT 1
          = r2ToLPu a.c0 * (r2ToLPu b.c1 * uT 1) + (r2ToLPu a.c1 * uT 1) * r2ToLPu b.c0 -
              r2ToLPu a.c2 * r2ToLPu b.c2 * (uT 3 * uT 1) := by ring
        _ = r2ToLPu a.c0 * (r2ToLPu b.c1 * uT 1) + (r2ToLPu a.c1 * uT 1) * r2ToLPu b.c0 -
              r2ToLPu a.c2 * r2ToLPu b.c2 * (uT 2 * uT 2) := by rw [← h22]
        _ = _ := by ring
    · simp only [mul_c2, map_add, map_mul, L3.mul_c2]
      calc (r2ToLPu a.c0 * r2ToLPu b.c2 + r2ToLPu a.c1 * r2ToLPu b.c1 +
            r2ToLPu a.c2 * r2ToLPu b.c0) * uT 2
          = r2ToLPu a.c0 * (r2ToLPu b.c2 * uT 2) +
              r2ToLPu a.c1 * r2ToLPu b.c1 * (uT 1 * uT 1) +
              (r2ToLPu a.c2 * uT 2) * r2ToLPu b.c0 := by rw [h11]; ring
        _ = _ := by ring

def psiA : CubicRing →+* LL3 where
  toFun a := ⟨r2ToLPtu a.c0, r2ToLPtu a.c1 * tT 1, r2ToLPtu a.c2 * tT 2⟩
  map_one' := LL3.ext (by simp) (by simp) (by simp)
  map_zero' := LL3.ext (by simp) (by simp) (by simp)
  map_add' a b := LL3.ext (by simp) (by simp; ring) (by simp; ring)
  map_mul' a b := by
    have h11 : tT 1 * tT 1 = tT 2 := by rw [tT_mul]; norm_num
    have h12 : tT 1 * tT 2 = tT 3 := by rw [tT_mul]; norm_num
    have h22 : tT 2 * tT 2 = tT 3 * tT 1 := by rw [tT_mul, tT_mul]; rfl
    refine LL3.ext ?_ ?_ ?_
    · simp only [mul_c0, map_add, map_mul, r2ToLPtu_cubicP, LL3.mul_c0]
      calc r2ToLPtu a.c0 * r2ToLPtu b.c0 + tT 3 * pLL * (r2ToLPtu a.c1 * r2ToLPtu b.c2 +
            r2ToLPtu a.c2 * r2ToLPtu b.c1)
          = r2ToLPtu a.c0 * r2ToLPtu b.c0 + pLL * (r2ToLPtu a.c1 * r2ToLPtu b.c2 * (tT 1 * tT 2) +
              r2ToLPtu a.c2 * r2ToLPtu b.c1 * (tT 1 * tT 2)) := by rw [h12]; ring
        _ = _ := by ring
    · simp only [mul_c1, map_add, map_mul, r2ToLPtu_cubicP, LL3.mul_c1]
      calc (r2ToLPtu a.c0 * r2ToLPtu b.c1 + r2ToLPtu a.c1 * r2ToLPtu b.c0 +
            tT 3 * pLL * (r2ToLPtu a.c2 * r2ToLPtu b.c2)) * tT 1
          = r2ToLPtu a.c0 * (r2ToLPtu b.c1 * tT 1) + (r2ToLPtu a.c1 * tT 1) * r2ToLPtu b.c0 +
              pLL * (r2ToLPtu a.c2 * r2ToLPtu b.c2 * (tT 3 * tT 1)) := by ring
        _ = r2ToLPtu a.c0 * (r2ToLPtu b.c1 * tT 1) + (r2ToLPtu a.c1 * tT 1) * r2ToLPtu b.c0 +
              pLL * (r2ToLPtu a.c2 * r2ToLPtu b.c2 * (tT 2 * tT 2)) := by rw [← h22]
        _ = _ := by ring
    · simp only [mul_c2, map_add, map_mul, LL3.mul_c2]
      calc (r2ToLPtu a.c0 * r2ToLPtu b.c2 + r2ToLPtu a.c1 * r2ToLPtu b.c1 +
            r2ToLPtu a.c2 * r2ToLPtu b.c0) * tT 2
          = r2ToLPtu a.c0 * (r2ToLPtu b.c2 * tT 2) +
              r2ToLPtu a.c1 * r2ToLPtu b.c1 * (tT 1 * tT 1) +
              (r2ToLPtu a.c2 * tT 2) * r2ToLPtu b.c0 := by rw [h11]; ring
        _ = _ := by ring

lemma phi1A_bXZ : phi1A (bXZ : CubicRing) = L3.ofLPu (uT 1) := by
  refine L3.ext ?_ ?_ ?_ <;> simp [phi1A, bXZ, X, Z, varX, varZ, r2ToLPu, L3.ofLPu]

lemma psiA_bXZ : psiA (bXZ : CubicRing) = LL3.ofLPtu (tT 1 * LaurentPolynomial.C (uT 1)) := by
  refine LL3.ext ?_ ?_ ?_ <;> simp [psiA, bXZ, X, Z, varX, varZ, r2ToLPtu, LL3.ofLPtu]

lemma psiA_bTZ2 : psiA (bTZ2 : CubicRing) = LL3.ofLPtu (tT 1) := by
  refine LL3.ext ?_ ?_ ?_ <;>
    simp [psiA, bTZ2, T, Z, ofR0, ofR2, varZ, r2ToLPtu, LL3.ofLPtu, r0ToLPtu_X, pow_two]

lemma isUnit_phi1A_bXZ : IsUnit (phi1A (bXZ : CubicRing)) := by
  rw [phi1A_bXZ]
  exact (LaurentPolynomial.isUnit_T (1 : ℤ)).map L3.ofLPu

lemma isUnit_psiA_bXZ : IsUnit (psiA (bXZ : CubicRing)) := by
  rw [psiA_bXZ]
  exact ((LaurentPolynomial.isUnit_T (1 : ℤ)).mul
    ((LaurentPolynomial.isUnit_T (1 : ℤ)).map LaurentPolynomial.C)).map LL3.ofLPtu

lemma isUnit_psiA_bTZ2 : IsUnit (psiA (bTZ2 : CubicRing)) := by
  rw [psiA_bTZ2]
  exact (LaurentPolynomial.isUnit_T (1 : ℤ)).map LL3.ofLPtu

def phi1Away : Away BGrading bXZ →+* L3 :=
  (IsLocalization.Away.lift bXZ isUnit_phi1A_bXZ (g := phi1A.comp BSubring.subtype)).comp
    (algebraMap (Away BGrading bXZ) (Localization.Away bXZ))

def psi1Away : Away BGrading bXZ →+* LL3 :=
  (IsLocalization.Away.lift bXZ isUnit_psiA_bXZ (g := psiA.comp BSubring.subtype)).comp
    (algebraMap (Away BGrading bXZ) (Localization.Away bXZ))

def psi2Away : Away BGrading bTZ2 →+* LL3 :=
  (IsLocalization.Away.lift bTZ2 isUnit_psiA_bTZ2 (g := psiA.comp BSubring.subtype)).comp
    (algebraMap (Away BGrading bTZ2) (Localization.Away bTZ2))

lemma isUnit_psiA_bXZ_bTZ2 : IsUnit (psiA ((bXZ * bTZ2 : BRing) : CubicRing)) := by
  rw [Subring.coe_mul, map_mul]
  exact isUnit_psiA_bXZ.mul isUnit_psiA_bTZ2

def psi12Away : Away BGrading (bXZ * bTZ2) →+* LL3 :=
  (IsLocalization.Away.lift (bXZ * bTZ2) isUnit_psiA_bXZ_bTZ2
    (g := psiA.comp BSubring.subtype)).comp
    (algebraMap (Away BGrading (bXZ * bTZ2)) (Localization.Away (bXZ * bTZ2)))

private lemma away_lift_mk {S : Type} [CommRing S] (g : BRing) {d : ℕ} (hg : g ∈ BGrading d)
    (F : CubicRing →+* S) (hU : IsUnit (F (g : CubicRing))) (inv : S)
    (hinv : F (g : CubicRing) * inv = 1) (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • d)) :
    ((IsLocalization.Away.lift g hU (g := F.comp BSubring.subtype)).comp
      (algebraMap (Away BGrading g) (Localization.Away g))) (Away.mk BGrading hg n b hb) =
      F (b : CubicRing) * inv ^ n := by
  let L : Localization.Away g →+* S :=
    IsLocalization.Away.lift g hU (g := F.comp BSubring.subtype)
  change L (Away.mk BGrading hg n b hb).val = _
  rw [Away.val_mk]
  let gn : Submonoid.powers g := ⟨g ^ n, ⟨n, rfl⟩⟩
  have hmk : Localization.mk b gn =
      algebraMap BRing (Localization.Away g) b * Localization.mk 1 gn := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  have hLb : L (algebraMap BRing (Localization.Away g) b) = F (b : CubicRing) :=
    IsLocalization.Away.lift_eq (S := Localization.Away g) (x := g)
      (g := F.comp BSubring.subtype) hU b
  have hLg : L (algebraMap BRing (Localization.Away g) (g ^ n)) = F (g : CubicRing) ^ n := by
    have h := IsLocalization.Away.lift_eq (S := Localization.Away g) (x := g)
      (g := F.comp BSubring.subtype) hU (g ^ n)
    simpa [L, map_pow] using h
  have h1 : L (Localization.mk 1 gn) * F (g : CubicRing) ^ n = 1 := by
    rw [← hLg, ← map_mul]
    have hm : Localization.mk (1 : BRing) gn *
        algebraMap BRing (Localization.Away g) (g ^ n) = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
      exact Localization.mk_self gn
    rw [hm, map_one]
  have hL1 : L (Localization.mk 1 gn) = inv ^ n := by
    calc L (Localization.mk 1 gn)
        = L (Localization.mk 1 gn) * (F (g : CubicRing) * inv) ^ n := by rw [hinv, one_pow, mul_one]
      _ = (L (Localization.mk 1 gn) * F (g : CubicRing) ^ n) * inv ^ n := by rw [mul_pow]; ring
      _ = inv ^ n := by rw [h1, one_mul]
  rw [hmk, map_mul, hLb, hL1]

lemma phi1Away_mk (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • 1)) :
    phi1Away (Away.mk BGrading bXZ_mem n b hb) =
      phi1A (b : CubicRing) * L3.ofLPu (uT (-1)) ^ n := by
  refine away_lift_mk bXZ bXZ_mem phi1A isUnit_phi1A_bXZ (L3.ofLPu (uT (-1))) ?_ n b hb
  rw [phi1A_bXZ, ← map_mul, uT_mul, add_neg_cancel, uT, LaurentPolynomial.T_zero, map_one]

lemma psi1Away_mk (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • 1)) :
    psi1Away (Away.mk BGrading bXZ_mem n b hb) =
      psiA (b : CubicRing) * LL3.ofLPtu (tT (-1) * LaurentPolynomial.C (uT (-1))) ^ n := by
  refine away_lift_mk bXZ bXZ_mem psiA isUnit_psiA_bXZ
    (LL3.ofLPtu (tT (-1) * LaurentPolynomial.C (uT (-1)))) ?_ n b hb
  rw [psiA_bXZ, ← map_mul]
  have h1 : tT 1 * LaurentPolynomial.C (uT 1) * (tT (-1) * LaurentPolynomial.C (uT (-1))) = 1 := by
    calc tT 1 * LaurentPolynomial.C (uT 1) * (tT (-1) * LaurentPolynomial.C (uT (-1)))
        = (tT 1 * tT (-1)) * LaurentPolynomial.C (uT 1 * uT (-1)) := by rw [map_mul]; ring
      _ = 1 := by rw [tT_mul, uT_mul]; simp [tT, uT]
  rw [h1, map_one]

lemma psi2Away_mk (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • 1)) :
    psi2Away (Away.mk BGrading bTZ2_mem n b hb) =
      psiA (b : CubicRing) * LL3.ofLPtu (tT (-1)) ^ n := by
  refine away_lift_mk bTZ2 bTZ2_mem psiA isUnit_psiA_bTZ2 (LL3.ofLPtu (tT (-1))) ?_ n b hb
  rw [psiA_bTZ2, ← map_mul, tT_mul, add_neg_cancel, tT, LaurentPolynomial.T_zero, map_one]

lemma psi12Away_mk (n : ℕ) (b : BRing) (hb : b ∈ BGrading (n • (1 + 1))) :
    psi12Away (Away.mk BGrading (SetLike.mul_mem_graded bXZ_mem bTZ2_mem) n b hb) =
      psiA (b : CubicRing) * LL3.ofLPtu (tT (-2) * LaurentPolynomial.C (uT (-1))) ^ n := by
  refine away_lift_mk (bXZ * bTZ2) (SetLike.mul_mem_graded bXZ_mem bTZ2_mem) psiA
    isUnit_psiA_bXZ_bTZ2 (LL3.ofLPtu (tT (-2) * LaurentPolynomial.C (uT (-1)))) ?_ n b hb
  rw [Subring.coe_mul, map_mul, psiA_bXZ, psiA_bTZ2, ← map_mul, ← map_mul]
  have h1 : tT 1 * LaurentPolynomial.C (uT 1) * tT 1 *
      (tT (-2) * LaurentPolynomial.C (uT (-1))) = 1 := by
    calc tT 1 * LaurentPolynomial.C (uT 1) * tT 1 *
          (tT (-2) * LaurentPolynomial.C (uT (-1)))
        = (tT 1 * tT 1 * tT (-2)) * LaurentPolynomial.C (uT 1 * uT (-1)) := by
            rw [map_mul]; ring
      _ = 1 := by rw [tT_mul, tT_mul, uT_mul]; simp [tT, uT]
  rw [h1, map_one]

lemma psi12Away_comp_awayMap_1 (z : Away BGrading bXZ) :
    psi12Away (awayMap BGrading bTZ2_mem rfl z) = psi1Away z := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading bXZ_mem z
  rw [awayMap_mk, psi1Away_mk, psi12Away_mk]
  rw [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, psiA_bTZ2, mul_assoc, ← mul_pow,
      ← map_mul]
  congr 2
  have h2 : tT 1 * (tT (-2) * LaurentPolynomial.C (uT (-1))) =
      tT (-1) * LaurentPolynomial.C (uT (-1)) := by
    calc tT 1 * (tT (-2) * LaurentPolynomial.C (uT (-1)))
        = (tT 1 * tT (-2)) * LaurentPolynomial.C (uT (-1)) := by ring
      _ = tT (-1) * LaurentPolynomial.C (uT (-1)) := by rw [tT_mul]; norm_num
  rw [h2]

private lemma lift_comp_val_awayMap {S : Type} [CommRing S] (F : BRing →+* S)
    (f g x : BRing) {d : ℕ} (hg : g ∈ BGrading d) (hx : x = f * g)
    (hUf : IsUnit (F f)) (hUx : IsUnit (F x)) (z : Away BGrading f) :
    ((IsLocalization.Away.lift x hUx (g := F)).comp
      (algebraMap (Away BGrading x) (Localization.Away x))) (awayMap BGrading hg hx z) =
    ((IsLocalization.Away.lift f hUf (g := F)).comp
      (algebraMap (Away BGrading f) (Localization.Away f))) z := by
  change IsLocalization.Away.lift x hUx (g := F) (awayMap BGrading hg hx z).val =
    IsLocalization.Away.lift f hUf (g := F) z.val
  rw [HomogeneousLocalization.val_awayMap]
  let Lx : Localization.Away x →+* S := IsLocalization.Away.lift x hUx (g := F)
  let Lf : Localization.Away f →+* S := IsLocalization.Away.lift f hUf (g := F)
  let M : Localization.Away f →+* Localization.Away x :=
    Localization.awayLift (algebraMap BRing (Localization.Away x)) f
      (isUnit_of_dvd_unit (map_dvd _ ⟨g, hx⟩) (IsLocalization.Away.algebraMap_isUnit x))
  have hcomp : Lx.comp M = Lf := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    refine RingHom.ext fun a => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, M, Lx, Lf]
    rw [IsLocalization.Away.lift_eq (S := Localization.Away f),
        IsLocalization.Away.lift_eq (S := Localization.Away x),
        IsLocalization.Away.lift_eq (S := Localization.Away f)]
  exact congrArg (fun φ : Localization.Away f →+* S => φ z.val) hcomp

lemma psi12Away_comp_awayMap_2 (z : Away BGrading bTZ2) :
    psi12Away (awayMap BGrading bXZ_mem (mul_comm _ _) z) = psi2Away z :=
  lift_comp_val_awayMap (psiA.comp BSubring.subtype) bTZ2 bXZ (bXZ * bTZ2) bXZ_mem
    (mul_comm _ _) isUnit_psiA_bTZ2 isUnit_psiA_bXZ_bTZ2 z

/-! ### The two 10-line Laurent coefficient identities -/

lemma coeff_mul_T_LP {R : Type*} [CommRing R] (p : LaurentPolynomial R) (m k : ℤ) :
    (p * LaurentPolynomial.T m).coeff k = p.coeff (k - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

lemma coeff_C_mul_LP {R : Type*} [CommRing R] (q : R) (p : LaurentPolynomial R) (k : ℤ) :
    (LaurentPolynomial.C q * p).coeff k = q * p.coeff k := by
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul]

lemma coeff_C_mul_T_LP {R : Type*} [CommRing R] (q : R) (m k : ℤ) :
    (LaurentPolynomial.C q * LaurentPolynomial.T m).coeff k = if k = m then q else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : k = m
  · subst h; simp
  · simp [h, Ne.symm h]

lemma coeff_r0ToLPtu (c : R0) (k : ℤ) :
    (r0ToLPtu c).coeff k =
      LaurentPolynomial.C (if 0 ≤ k then c.coeff k.toNat else 0) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    have hmon : r0ToLPtu (Polynomial.monomial n a) =
        LaurentPolynomial.C (LaurentPolynomial.C a) * tT (n : ℤ) := by
      simp [r0ToLPtu, Polynomial.toLaurent_C_mul_T, tT]
    rw [hmon, tT, coeff_C_mul_T_LP]
    by_cases hk : k = (n : ℤ)
    · subst hk; simp
    · rw [if_neg hk]
      split_ifs with h0
      · have hne : n ≠ k.toNat := by omega
        simp [Polynomial.coeff_monomial, hne]
      · simp

lemma r2ToLPtu_coeff_neg_u (r : R2) (a b : ℤ) (hb : b < 0) :
    ((r2ToLPtu r).coeff a).coeff b = 0 := by
  induction r using MvPolynomial.induction_on' with
  | monomial s c =>
    simp only [r2ToLPtu, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    have hprod : (∏ x ∈ s.support,
        (if x = (0 : Fin 2) then tT 1 * LaurentPolynomial.C (uT 1) else 1) ^ s x) =
        tT (s 0) * LaurentPolynomial.C (uT (s 0)) := by
      have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
      rw [Finset.prod_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
      simp [tT, uT, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    rw [hprod]
    have hrew : r0ToLPtu c * (tT (s 0) * LaurentPolynomial.C (uT (s 0))) =
        (LaurentPolynomial.C (uT (s 0)) * r0ToLPtu c) * tT (s 0) := by ring
    rw [hrew, tT, coeff_mul_T_LP, coeff_C_mul_LP, coeff_r0ToLPtu, mul_comm, uT, coeff_C_mul_T_LP]
    rw [if_neg (by omega)]
  | add p q hp hq => simp [map_add, hp, hq]

lemma r2ToLPtu_coeff_diag (r : R2) (k : ℤ) :
    ((r2ToLPtu r).coeff k).coeff k = (r2ToLPu r).coeff k := by
  induction r using MvPolynomial.induction_on' with
  | monomial s c =>
    simp only [r2ToLPtu, r2ToLPu, MvPolynomial.eval₂Hom_monomial, Finsupp.prod, RingHom.comp_apply]
    have hprod1 : (∏ x ∈ s.support,
        (if x = (0 : Fin 2) then tT 1 * LaurentPolynomial.C (uT 1) else 1) ^ s x) =
        tT (s 0) * LaurentPolynomial.C (uT (s 0)) := by
      have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
      rw [Finset.prod_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
      simp [tT, uT, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    have hprod2 : (∏ x ∈ s.support, (if x = (0 : Fin 2) then uT 1 else 1) ^ s x) = uT (s 0) := by
      have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
      rw [Finset.prod_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
      simp [uT, LaurentPolynomial.T_pow]
    rw [hprod1, hprod2]
    have hrew : r0ToLPtu c * (tT (s 0) * LaurentPolynomial.C (uT (s 0))) =
        (LaurentPolynomial.C (uT (s 0)) * r0ToLPtu c) * tT (s 0) := by ring
    rw [hrew, tT, coeff_mul_T_LP, coeff_C_mul_LP, coeff_r0ToLPtu, mul_comm, uT, coeff_C_mul_T_LP,
        coeff_C_mul_T_LP]
    by_cases hk : k = s 0
    · subst hk; simp [Polynomial.coeff_zero_eq_eval_zero]
    · simp [hk]
  | add p q hp hq => simp [map_add, hp, hq]

lemma phi1Away_c2_eq_psi1Away (z : Away BGrading bXZ) :
    (phi1Away z).c2.coeff 1 = ((psi1Away z).c2.coeff 1).coeff (-1) := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading bXZ_mem z
  rw [phi1Away_mk, psi1Away_mk]
  have hL : (phi1A (b : CubicRing) * L3.ofLPu (uT (-1)) ^ n).c2 =
      r2ToLPu (b : CubicRing).c2 * uT (2 - (n : ℤ)) := by
    rw [← map_pow, show uT (-1) ^ n = uT (-(n : ℤ)) by simp [uT, LaurentPolynomial.T_pow]]
    simp only [phi1A, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, L3.ofLPu, L3.mul_c2,
      mul_zero, zero_add, add_zero, mul_assoc]
    rw [uT_mul, sub_eq_add_neg]
  have hR : (psiA (b : CubicRing) *
      LL3.ofLPtu (tT (-1) * LaurentPolynomial.C (uT (-1))) ^ n).c2 =
      LaurentPolynomial.C (uT (-(n : ℤ))) * (r2ToLPtu (b : CubicRing).c2 * tT (2 - (n : ℤ))) := by
    rw [← map_pow, mul_pow, ← map_pow,
        show tT (-1) ^ n = tT (-(n : ℤ)) by simp [tT, LaurentPolynomial.T_pow],
        show uT (-1) ^ n = uT (-(n : ℤ)) by simp [uT, LaurentPolynomial.T_pow]]
    simp only [psiA, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LL3.ofLPtu, LL3.mul_c2,
      mul_zero, zero_add, add_zero]
    calc r2ToLPtu (b : CubicRing).c2 * tT 2 * (tT (-(n : ℤ)) * LaurentPolynomial.C (uT (-(n : ℤ))))
        = LaurentPolynomial.C (uT (-(n : ℤ))) *
            (r2ToLPtu (b : CubicRing).c2 * (tT 2 * tT (-(n : ℤ)))) := by ring
      _ = _ := by rw [tT_mul, sub_eq_add_neg]
  rw [hL, hR]
  rw [uT, coeff_mul_T_LP, coeff_C_mul_LP, tT, coeff_mul_T_LP, mul_comm, uT, coeff_mul_T_LP]
  have h1 : (1 : ℤ) - (2 - (n : ℤ)) = (n : ℤ) - 1 := by omega
  have h2 : (-1 : ℤ) - -(n : ℤ) = (n : ℤ) - 1 := by omega
  rw [h1, h2]
  exact (r2ToLPtu_coeff_diag (b : CubicRing).c2 ((n : ℤ) - 1)).symm

lemma psi2Away_c2_eq_zero (z : Away BGrading bTZ2) :
    ((psi2Away z).c2.coeff 1).coeff (-1) = 0 := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective BGrading bTZ2_mem z
  rw [psi2Away_mk]
  have hR : (psiA (b : CubicRing) * LL3.ofLPtu (tT (-1)) ^ n).c2 =
      r2ToLPtu (b : CubicRing).c2 * tT (2 - (n : ℤ)) := by
    rw [← map_pow, show tT (-1) ^ n = tT (-(n : ℤ)) by simp [tT, LaurentPolynomial.T_pow]]
    simp only [psiA, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LL3.ofLPtu, LL3.mul_c2,
      mul_zero, zero_add, add_zero, mul_assoc]
    rw [tT_mul, sub_eq_add_neg]
  rw [hR, tT, coeff_mul_T_LP]
  exact r2ToLPtu_coeff_neg_u (b : CubicRing).c2 _ (-1) (by omega)

lemma phi1Away_c2_eq_zero_of_compat (z1 : Away BGrading bXZ) (z2 : Away BGrading bTZ2)
    (h : awayMap BGrading bTZ2_mem rfl z1 = awayMap BGrading bXZ_mem (mul_comm _ _) z2) :
    (phi1Away z1).c2.coeff 1 = 0 := by
  rw [phi1Away_c2_eq_psi1Away, ← psi12Away_comp_awayMap_1, h, psi12Away_comp_awayMap_2]
  exact psi2Away_c2_eq_zero z2

/-- The concrete witness element `bY2 / bXZ` in `Away BGrading bXZ`. -/
def y2OverXZ : Away BGrading bXZ :=
  Away.mk BGrading bXZ_mem 1 bY2 (by simpa using bY2_mem)

lemma phi1Away_y2OverXZ_coeff : (phi1Away y2OverXZ).c2.coeff 1 = 1 := by
  unfold y2OverXZ
  rw [phi1Away_mk, pow_one]
  have hval : (phi1A (bY2 : CubicRing) * L3.ofLPu (uT (-1))).c2 = uT 1 := by
    have hY2 : (bY2 : CubicRing) = ⟨0, 0, 1⟩ := by
      apply CubicRing.ext <;> simp [bY2, Y, pow_two]
    rw [hY2]
    simp only [phi1A, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_zero, map_one,
      one_mul, L3.ofLPu, L3.mul_c2, mul_zero, zero_add, add_zero]
    rw [uT_mul]; norm_num
  rw [hval, uT, LaurentPolynomial.T_apply]
  simp

/-! ### The origin `s₀ = ker(eval 0) ∈ 𝔸¹_ℚ`, morphism `τ : Spec L3 ⟶ p.fiber s₀`, and gluing -/

def s0 : Spec (CommRingCat.of R0) :=
  (⟨RingHom.ker (Polynomial.evalRingHom (0 : ℚ)), RingHom.ker_isPrime _⟩ : PrimeSpectrum R0)

instance : s0.asIdeal.IsPrime := PrimeSpectrum.isPrime s0

def resToQ : s0.asIdeal.ResidueField →+* ℚ :=
  Ideal.ResidueField.lift s0.asIdeal (Polynomial.evalRingHom (0 : ℚ)) le_rfl (fun x hx =>
    isUnit_iff_ne_zero.mpr (by simpa [s0, RingHom.mem_ker] using hx))

lemma resToQ_algebraMap (r : R0) :
    resToQ (algebraMap R0 s0.asIdeal.ResidueField r) = r.eval 0 :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ r

def kappa0Hom : (Spec (CommRingCat.of R0)).residueField s0 ⟶ CommRingCat.of ℚ :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of R0) s0).hom ≫ CommRingCat.ofHom resToQ

def kappa0ToQ : (Spec (CommRingCat.of R0)).residueField s0 →+* ℚ :=
  kappa0Hom.hom

private lemma le_preimage_top {X Y : Scheme.{0}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ => trivial

private lemma appTop_eq_appLE_top {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appTop = f.appLE ⊤ ⊤ (le_preimage_top f ⊤) := by
  change f.app ⊤ = f.app ⊤ ≫ X.presheaf.map (homOfLE (le_rfl : f ⁻¹ᵁ ⊤ ≤ f ⁻¹ᵁ ⊤)).op
  have h : (homOfLE (le_rfl : f ⁻¹ᵁ ⊤ ≤ f ⁻¹ᵁ ⊤) : f ⁻¹ᵁ ⊤ ⟶ f ⁻¹ᵁ ⊤) = 𝟙 (f ⁻¹ᵁ ⊤) :=
    Subsingleton.elim _ _
  rw [h, op_id, CategoryTheory.Functor.map_id, Category.comp_id]

lemma algebraMap_X_eq_zero_s0 :
    algebraMap R0 s0.asIdeal.ResidueField Polynomial.X = 0 := by
  rw [Ideal.algebraMap_residueField_eq_zero]
  simp [s0, RingHom.mem_ker]

lemma phi1Away_fromZero (r : R0) :
    phi1Away (fromZeroRingHom BGrading (Submonoid.powers bXZ) (BZeroEquiv.symm r)) =
      L3.ofQ (r.eval 0) := by
  have heq : fromZeroRingHom BGrading (Submonoid.powers bXZ) (BZeroEquiv.symm r) =
      Away.mk BGrading bXZ_mem 0 (BZeroEquiv.symm r).1 (by simp [(BZeroEquiv.symm r).2]) := by
    apply HomogeneousLocalization.val_injective; rw [Away.val_mk]; rfl
  rw [heq, phi1Away_mk, pow_zero, mul_one]
  have hB : ((BZeroEquiv.symm r : BRing) : CubicRing) = ofR0 r := by
    have h1 := BZeroEquiv.apply_symm_apply r
    rcases (mem_AGrading_zero_iff ((BZeroEquiv.symm r : BRing) : CubicRing)).mp
      ((mem_BGrading_iff 0 _).mp (BZeroEquiv.symm r).2) with ⟨s, hs⟩
    have hsr : s = r := by
      have h2 : AZeroEquiv ⟨((BZeroEquiv.symm r : BRing) : CubicRing),
          (mem_BGrading_iff 0 _).mp (BZeroEquiv.symm r).2⟩ = r := h1
      simpa [AZeroEquiv, AZeroHom, hs, ofR0, ofR2] using h2
    rw [hs, hsr]
  rw [hB]
  refine L3.ext ?_ ?_ ?_ <;> simp [phi1A, ofR0, ofR2, r2ToLPu, L3.ofQ, L3.ofLPu]

/-- Scheme morphism `τ : Spec L3 ⟶ (vMap ≫ qMap).fiber s0` landing in `V₁` over `D₊(bXZ)`. -/
def tauL3 : Spec (CommRingCat.of L3) ⟶ (vMap ≫ qMap).fiber s0 :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom phi1Away) ≫ Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one)
    (Spec.map (kappa0Hom ≫ CommRingCat.ofHom L3.ofQ))
    (by
      rw [vMap_comp_qMap, Category.assoc, pMap, ← Category.assoc (Proj.awayι _ _ _ _),
          Proj.awayι_toSpecZero, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
          ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
          ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext; refine RingHom.ext fun r => ?_
      simp only [kappa0Hom, Category.assoc, Iso.inv_hom_id_assoc, CommRingCat.hom_comp,
        CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
      change phi1Away (fromZeroRingHom BGrading (Submonoid.powers bXZ) (BZeroEquiv.symm r)) =
        L3.ofQ (resToQ (algebraMap R0 s0.asIdeal.ResidueField r))
      rw [phi1Away_fromZero, resToQ_algebraMap])

lemma tauL3_comp_fiberι :
    tauL3 ≫ (vMap ≫ qMap).fiberι s0 =
      Spec.map (CommRingCat.ofHom phi1Away) ≫ Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one :=
  pullback.lift_fst _ _ _

lemma tauL3_comp_fiberToSpec :
    tauL3 ≫ (vMap ≫ qMap).fiberToSpecResidueField s0 =
      Spec.map (kappa0Hom ≫ CommRingCat.ofHom L3.ofQ) :=
  pullback.lift_snd _ _ _

/-- Open `W = vMap⁻¹(D₊(Z)) = D₊(bXZ) ⊔ D₊(bTZ2)` and its fiber preimage `Ws`. -/
abbrev WOpen : XScheme.Opens := vMap ⁻¹ᵁ Proj.basicOpen AGrading Z
abbrev V1Open : ((vMap ≫ qMap).fiber s0).Opens :=
  (vMap ≫ qMap).fiberι s0 ⁻¹ᵁ Proj.basicOpen BGrading bXZ
abbrev V2Open : ((vMap ≫ qMap).fiber s0).Opens :=
  (vMap ≫ qMap).fiberι s0 ⁻¹ᵁ Proj.basicOpen BGrading bTZ2
abbrev WsOpen : ((vMap ≫ qMap).fiber s0).Opens := (vMap ≫ qMap).fiberι s0 ⁻¹ᵁ WOpen

lemma WsOpen_eq : WsOpen = V1Open ⊔ V2Open := by
  change (vMap ≫ qMap).fiberι s0 ⁻¹ᵁ (vMap ⁻¹ᵁ Proj.basicOpen AGrading Z) = _
  rw [vMap_preimage_basicOpen_Z]
  rfl

lemma tauL3_preimage_V1 : (⊤ : (Spec (CommRingCat.of L3)).Opens) ≤ tauL3 ⁻¹ᵁ V1Open := by
  intro x _
  change ((tauL3 ≫ (vMap ≫ qMap).fiberι s0) x) ∈ Proj.basicOpen BGrading bXZ
  rw [tauL3_comp_fiberι, ← Proj.opensRange_awayι BGrading bXZ bXZ_mem Nat.zero_lt_one]
  exact ⟨Spec.map (CommRingCat.ofHom phi1Away) x, rfl⟩

lemma tauL3_preimage_Ws : (⊤ : (Spec (CommRingCat.of L3)).Opens) ≤ tauL3 ⁻¹ᵁ WsOpen :=
  tauL3_preimage_V1.trans (Scheme.Hom.preimage_mono tauL3 (WsOpen_eq ▸ le_sup_left))

/-- Pullback of sections `Γ(X_s0, Ws) →+* L3` along `τ`. -/
def evalWsL3 : Γ((vMap ≫ qMap).fiber s0, WsOpen) →+* L3 :=
  (tauL3.appLE WsOpen ⊤ tauL3_preimage_Ws ≫ (Scheme.ΓSpecIso (CommRingCat.of L3)).hom).hom

/-- Pullback of sections `Γ(X_s0, V1) →+* L3` along `τ`. -/
def evalV1L3 : Γ((vMap ≫ qMap).fiber s0, V1Open) →+* L3 :=
  (tauL3.appLE V1Open ⊤ tauL3_preimage_V1 ≫ (Scheme.ΓSpecIso (CommRingCat.of L3)).hom).hom

lemma evalV1L3_res (h : Γ((vMap ≫ qMap).fiber s0, WsOpen)) :
    evalV1L3 (((vMap ≫ qMap).fiber s0).presheaf.map
      (homOfLE (WsOpen_eq ▸ le_sup_left : V1Open ≤ WsOpen)).op h) = evalWsL3 h := by
  unfold evalV1L3 evalWsL3
  have hmap : ((vMap ≫ qMap).fiber s0).presheaf.map
      (homOfLE (WsOpen_eq ▸ le_sup_left : V1Open ≤ WsOpen)).op ≫
      tauL3.appLE V1Open ⊤ tauL3_preimage_V1 = tauL3.appLE WsOpen ⊤ tauL3_preimage_Ws :=
    tauL3.map_appLE tauL3_preimage_V1 _
  have := congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (CommRingCat.of L3)).hom).hom h) hmap
  simpa only [Category.assoc, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    using this

private lemma awayToSection_comp_awayι_appLE {d : ℕ} (g : BRing) (hg : g ∈ BGrading d)
    (hd : 0 < d) (hle : ⊤ ≤ Proj.awayι BGrading g hg hd ⁻¹ᵁ Proj.basicOpen BGrading g) :
    Proj.awayToSection BGrading g ≫
      (Proj.awayι BGrading g hg hd).appLE (Proj.basicOpen BGrading g) ⊤ hle =
      (Scheme.ΓSpecIso (CommRingCat.of (Away BGrading g))).inv := by
  have hle1 : (⊤ : (Proj.basicOpen BGrading g).toScheme.Opens) ≤
      (Proj.basicOpen BGrading g).ι ⁻¹ᵁ Proj.basicOpen BGrading g := fun x _ => x.2
  have hle2 : (⊤ : (Spec (CommRingCat.of (Away BGrading g))).Opens) ≤
      (Proj.basicOpenIsoSpec BGrading g hg hd).inv ⁻¹ᵁ ⊤ := le_preimage_top _ _
  have hsplit : (Proj.awayι BGrading g hg hd).appLE (Proj.basicOpen BGrading g) ⊤ hle =
      (Proj.basicOpen BGrading g).ι.appLE (Proj.basicOpen BGrading g) ⊤ hle1 ≫
      (Proj.basicOpenIsoSpec BGrading g hg hd).inv.appLE ⊤ ⊤ hle2 :=
    (Scheme.Hom.appLE_comp_appLE (Proj.basicOpenIsoSpec BGrading g hg hd).inv
      (Proj.basicOpen BGrading g).ι (Proj.basicOpen BGrading g) ⊤ ⊤ hle1 hle2).symm
  have hι : (Proj.basicOpen BGrading g).ι.appLE (Proj.basicOpen BGrading g) ⊤ hle1 =
      (Proj.basicOpen BGrading g).topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    change XScheme.presheaf.map (homOfLE _).op =
      XScheme.presheaf.map (eqToHom (Proj.basicOpen BGrading g).ι_image_top).op
    exact congrArg (fun u : (Proj.basicOpen BGrading g).ι ''ᵁ ⊤ ⟶ Proj.basicOpen BGrading g =>
      XScheme.presheaf.map u.op) (Subsingleton.elim _ _)
  have h3 : (Proj.basicOpenIsoSpec BGrading g hg hd).inv.appLE ⊤ ⊤ hle2 =
      (Proj.basicOpenIsoSpec BGrading g hg hd).inv.appTop :=
    (appTop_eq_appLE_top _).symm
  rw [hsplit, hι, h3, ← Category.assoc]
  have htop : (Proj.basicOpenToSpec BGrading g).appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection BGrading g ≫
        (Proj.basicOpen BGrading g).topIso.inv :=
    Proj.basicOpenToSpec_app_top BGrading g
  have h4 : (Scheme.ΓSpecIso _).hom ≫ (Proj.awayToSection BGrading g ≫
      (Proj.basicOpen BGrading g).topIso.inv) ≫
      (Proj.basicOpenIsoSpec BGrading g hg hd).inv.appTop = 𝟙 _ := by
    rw [← Category.assoc, ← htop, ← Proj.basicOpenIsoSpec_hom BGrading g hg hd,
        ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [← Iso.eq_inv_comp] at h4
  simpa [Category.assoc] using h4

lemma evalV1L3_fiberι_awayToSection (z : Away BGrading bXZ) :
    evalV1L3 (((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ)
      ((Proj.awayToSection BGrading bXZ).hom z)) = phi1Away z := by
  unfold evalV1L3
  have h1 : Proj.awayToSection BGrading bXZ ≫
      ((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ) ≫
      tauL3.appLE V1Open ⊤ tauL3_preimage_V1 ≫
      (Scheme.ΓSpecIso (CommRingCat.of L3)).hom = CommRingCat.ofHom phi1Away := by
    have hcomp : ((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ) ≫
        tauL3.appLE V1Open ⊤ tauL3_preimage_V1 =
        (tauL3 ≫ (vMap ≫ qMap).fiberι s0).appLE (Proj.basicOpen BGrading bXZ) ⊤
          tauL3_preimage_V1 := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rw [reassoc_of% hcomp]
    have hpre1 : ⊤ ≤ Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one ⁻¹ᵁ
        Proj.basicOpen BGrading bXZ := by
      rw [← Proj.opensRange_awayι BGrading bXZ bXZ_mem Nat.zero_lt_one]
      intro y _; exact ⟨y, rfl⟩
    have htau_app : (tauL3 ≫ (vMap ≫ qMap).fiberι s0).appLE (Proj.basicOpen BGrading bXZ) ⊤
        tauL3_preimage_V1 =
        (Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one).appLE (Proj.basicOpen BGrading bXZ) ⊤
          hpre1 ≫
        (Spec.map (CommRingCat.ofHom phi1Away)).appTop := by
      have hsub_aux : ∀ (f g : Spec (CommRingCat.of L3) ⟶ XScheme) (heq : f = g)
          (hf : ⊤ ≤ f ⁻¹ᵁ Proj.basicOpen BGrading bXZ),
          f.appLE (Proj.basicOpen BGrading bXZ) ⊤ hf =
            g.appLE (Proj.basicOpen BGrading bXZ) ⊤ (heq ▸ hf) := by
        rintro f _ rfl _; rfl
      have hsub := hsub_aux _ _ tauL3_comp_fiberι tauL3_preimage_V1
      have hlhs : (Spec.map (CommRingCat.ofHom phi1Away) ≫
          Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one).appLE (Proj.basicOpen BGrading bXZ) ⊤
            (tauL3_comp_fiberι ▸ tauL3_preimage_V1) =
          (Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one).appLE (Proj.basicOpen BGrading bXZ) ⊤
            hpre1 ≫
          (Spec.map (CommRingCat.ofHom phi1Away)).appTop := by
        rw [appTop_eq_appLE_top,
            Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom phi1Away))
              (Proj.awayι BGrading bXZ bXZ_mem Nat.zero_lt_one) (Proj.basicOpen BGrading bXZ) ⊤ ⊤
              hpre1 (le_preimage_top _ _)]
      exact hsub.trans hlhs
    rw [htau_app, ← Category.assoc, ← Category.assoc,
        awayToSection_comp_awayι_appLE bXZ bXZ_mem Nat.zero_lt_one hpre1, Category.assoc,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => g.hom z) h1

/-- Construct the glued global section `h : Γ((vMap ≫ qMap).fiber s0, WsOpen)`
restricting to `(y2OverXZ)|_{V₁}` on `V₁` and `0` on `V₂`. -/
lemma exists_glued_witness :
    ∃ h : Γ((vMap ≫ qMap).fiber s0, WsOpen), evalWsL3 h = phi1Away y2OverXZ := by
  let s1 : Γ((vMap ≫ qMap).fiber s0, V1Open) :=
    (((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ)).hom
      ((Proj.awayToSection BGrading bXZ).hom y2OverXZ)
  let s2 : Γ((vMap ≫ qMap).fiber s0, V2Open) := 0
  let Ucov : Fin 2 → ((vMap ≫ qMap).fiber s0).Opens := ![V1Open, V2Open]
  let sf : ∀ i : Fin 2, Γ((vMap ≫ qMap).fiber s0, Ucov i) := fun i =>
    match i with
    | 0 => s1
    | 1 => s2
  have hs1_zero : (((vMap ≫ qMap).fiber s0).presheaf.map
      (homOfLE (inf_le_left : V1Open ⊓ V2Open ≤ V1Open)).op).hom s1 = 0 := by
    have hV12 : V1Open ⊓ V2Open =
        (vMap ≫ qMap).fiberι s0 ⁻¹ᵁ Proj.basicOpen BGrading (bXZ * bTZ2) := by
      change ((vMap ≫ qMap).fiberι s0 ⁻¹ᵁ Proj.basicOpen BGrading bXZ) ⊓
        ((vMap ≫ qMap).fiberι s0 ⁻¹ᵁ Proj.basicOpen BGrading bTZ2) = _
      rw [Proj.basicOpen_mul]
      rfl
    have hbY2_eq : bY2 * bTZ2 = (BZeroEquiv.symm Polynomial.X).1 * bYZ ^ 2 := by
      apply Subtype.ext
      have hB : ((BZeroEquiv.symm Polynomial.X : BRing) : CubicRing) = T := by
        have h1 := BZeroEquiv.apply_symm_apply Polynomial.X
        rcases (mem_AGrading_zero_iff ((BZeroEquiv.symm Polynomial.X : BRing) : CubicRing)).mp
          ((mem_BGrading_iff 0 _).mp (BZeroEquiv.symm Polynomial.X).2) with ⟨r, hr⟩
        have hrX : r = Polynomial.X := by
          have h2 : AZeroEquiv ⟨((BZeroEquiv.symm Polynomial.X : BRing) : CubicRing),
              (mem_BGrading_iff 0 _).mp (BZeroEquiv.symm Polynomial.X).2⟩ = Polynomial.X := h1
          simpa [AZeroEquiv, AZeroHom, hr, ofR0, ofR2] using h2
        rw [hr, hrX]; rfl
      simp only [Subring.coe_mul, Subring.coe_pow, hB, bY2, bTZ2, bYZ]
      ring
    have hAway : awayMap BGrading bTZ2_mem rfl y2OverXZ =
        fromZeroRingHom BGrading (Submonoid.powers (bXZ * bTZ2)) (BZeroEquiv.symm Polynomial.X) *
          Away.mk BGrading (SetLike.mul_mem_graded bXZ_mem bTZ2_mem) 1 (bYZ ^ 2)
            (by simpa [pow_two] using SetLike.mul_mem_graded bYZ_mem bYZ_mem) := by
      apply awayBToFrac_injective (mul_ne_zero bXZ_ne_zero bTZ2_ne_zero)
        (SetLike.mul_mem_graded bXZ_mem bTZ2_mem)
      rw [map_mul, awayBToFrac_fromZero _ (SetLike.mul_mem_graded bXZ_mem bTZ2_mem),
          awayBToFrac_mk _ (SetLike.mul_mem_graded bXZ_mem bTZ2_mem),
          awayBToFrac_awayMap bXZ_ne_zero _ bXZ_mem bTZ2_mem rfl]
      unfold y2OverXZ
      rw [awayBToFrac_mk bXZ_ne_zero bXZ_mem, pow_one, pow_one]
      have hTZ2 : algebraMap CubicRing FracA (bTZ2 : CubicRing) ≠ 0 :=
        fun h => bTZ2_ne_zero (Subtype.ext (IsFractionRing.injective CubicRing FracA
          (h.trans (map_zero _).symm)))
      rw [← mul_div_assoc, ← map_mul, ← Subring.coe_mul, ← hbY2_eq, Subring.coe_mul,
          Subring.coe_mul, map_mul, map_mul, mul_div_mul_right _ _ hTZ2]
    have hsec := congrArg (fun u => (Proj.awayToSection BGrading (bXZ * bTZ2)).hom u) hAway
    have hnat := congrArg (fun g => g.hom y2OverXZ)
      (Proj.awayMap_awayToSection BGrading bTZ2_mem (f := bXZ) (x := bXZ * bTZ2) rfl)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at hnat
    rw [hnat, map_mul] at hsec
    have ht_sec : (Proj.awayToSection BGrading (bXZ * bTZ2)).hom
        (fromZeroRingHom BGrading (Submonoid.powers (bXZ * bTZ2)) (BZeroEquiv.symm Polynomial.X)) =
        ((vMap ≫ qMap).appLE ⊤ (Proj.basicOpen BGrading (bXZ * bTZ2))
          (le_preimage_top _ _)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X) := by
      have hdeg12 : bXZ * bTZ2 ∈ BGrading (1 + 1) := SetLike.mul_mem_graded bXZ_mem bTZ2_mem
      have hcomp_p : Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega) ≫ (vMap ≫ qMap) =
          Spec.map (CommRingCat.ofHom ((fromZeroRingHom BGrading _).comp
            BZeroEquiv.symm.toRingHom)) := by
        rw [vMap_comp_qMap, pMap, ← Category.assoc,
            Proj.awayι_toSpecZero BGrading (bXZ * bTZ2) hdeg12 (by omega), ← Spec.map_comp]; rfl
      have happ := congrArg (fun f => f.appTop ≫ (Scheme.ΓSpecIso _).hom) hcomp_p
      have hpre12 : (⊤ : (Spec (CommRingCat.of (Away BGrading (bXZ * bTZ2)))).Opens) ≤
          Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega) ⁻¹ᵁ
            Proj.basicOpen BGrading (bXZ * bTZ2) := by
        rw [← Proj.opensRange_awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)]
        intro y _; exact ⟨y, rfl⟩
      have hleft : (Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega) ≫ (vMap ≫ qMap)).appTop =
          (vMap ≫ qMap).appLE ⊤ (Proj.basicOpen BGrading (bXZ * bTZ2)) (le_preimage_top _ _) ≫
          (Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)).appLE
            (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ hpre12 := by
        rw [appTop_eq_appLE_top,
            ← Scheme.Hom.appLE_comp_appLE (Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega))
              (vMap ≫ qMap) ⊤ (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ (le_preimage_top _ _) hpre12]
      rw [hleft, Category.assoc] at happ
      have hinv_sec : Proj.awayToSection BGrading (bXZ * bTZ2) ≫
          (Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)).appLE
            (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ hpre12 ≫
          (Scheme.ΓSpecIso _).hom = 𝟙 _ := by
        rw [← Category.assoc,
            awayToSection_comp_awayι_appLE (bXZ * bTZ2) hdeg12 (by omega) hpre12,
            Iso.inv_hom_id]
      have hr := congrArg (fun g =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X)) happ
      rw [Scheme.ΓSpecIso_naturality] at hr
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply] at hr
      have hcancel0 : (Scheme.ΓSpecIso (CommRingCat.of R0)).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X) = Polynomial.X := by
        change ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv ≫
          (Scheme.ΓSpecIso (CommRingCat.of R0)).hom).hom Polynomial.X = _
        simp
      rw [hcancel0] at hr
      let hiso := Proj.basicOpenIsoAway BGrading (bXZ * bTZ2) hdeg12 (by omega)
      have hhiso_hom : hiso.hom = Proj.awayToSection BGrading (bXZ * bTZ2) := rfl
      have hsec_inj : Function.Injective ((Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)).appLE
            (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ hpre12 ≫
          (Scheme.ΓSpecIso _).hom).hom := by
        intro u v huv
        have hu := congrArg (fun g => g.hom (hiso.inv.hom u)) hinv_sec
        have hv := congrArg (fun g => g.hom (hiso.inv.hom v)) hinv_sec
        have hcu : (Proj.awayToSection BGrading (bXZ * bTZ2)).hom (hiso.inv.hom u) = u := by
          rw [← hhiso_hom]; change (hiso.inv ≫ hiso.hom).hom u = u; simp
        have hcv : (Proj.awayToSection BGrading (bXZ * bTZ2)).hom (hiso.inv.hom v) = v := by
          rw [← hhiso_hom]; change (hiso.inv ≫ hiso.hom).hom v = v; simp
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
          CommRingCat.hom_id, RingHom.id_apply, hcu, hcv] at hu hv
        have huv' : (Scheme.ΓSpecIso (CommRingCat.of (Away BGrading (bXZ * bTZ2)))).hom.hom
            (((Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)).appLE
              (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ hpre12).hom u) =
            (Scheme.ΓSpecIso (CommRingCat.of (Away BGrading (bXZ * bTZ2)))).hom.hom
            (((Proj.awayι BGrading (bXZ * bTZ2) hdeg12 (by omega)).appLE
              (Proj.basicOpen BGrading (bXZ * bTZ2)) ⊤ hpre12).hom v) :=
          huv
        have heq_inv : hiso.inv.hom u = hiso.inv.hom v := by rw [← hu, ← hv, huv']
        have := congrArg hiso.hom.hom heq_inv
        rw [hhiso_hom, hcu, hcv] at this
        exact this
      apply hsec_inj
      have hL_eval := congrArg (fun g =>
        g.hom (fromZeroRingHom BGrading _ (BZeroEquiv.symm Polynomial.X))) hinv_sec
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_id, RingHom.id_apply] at hL_eval
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hL_eval]
      exact hr.symm
    rw [ht_sec] at hsec
    have hpull_nat : (((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ)) ≫
        ((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (inf_le_left : V1Open ⊓ V2Open ≤ V1Open)).op =
        XScheme.presheaf.map (homOfLE (Proj.basicOpen_mono BGrading _ _ ⟨bTZ2, rfl⟩)).op ≫
        ((vMap ≫ qMap).fiberι s0).appLE (Proj.basicOpen BGrading (bXZ * bTZ2))
          (V1Open ⊓ V2Open) hV12.le := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hs1_eq := congrArg (fun g =>
      g.hom ((Proj.awayToSection BGrading bXZ).hom y2OverXZ)) hpull_nat
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hs1_eq
    rw [hs1_eq, hsec, map_mul]
    have hzero_t : (((vMap ≫ qMap).fiberι s0).appLE (Proj.basicOpen BGrading (bXZ * bTZ2))
        (V1Open ⊓ V2Open) hV12.le).hom
        (((vMap ≫ qMap).appLE ⊤ (Proj.basicOpen BGrading (bXZ * bTZ2))
          (le_preimage_top _ _)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X)) = 0 := by
      have hcomm : (vMap ≫ qMap).appLE ⊤ (Proj.basicOpen BGrading (bXZ * bTZ2))
            (le_preimage_top _ _) ≫
          ((vMap ≫ qMap).fiberι s0).appLE (Proj.basicOpen BGrading (bXZ * bTZ2))
            (V1Open ⊓ V2Open) hV12.le =
          ((Spec (CommRingCat.of R0)).fromSpecResidueField s0).appTop ≫
          ((vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ (V1Open ⊓ V2Open)
            (le_preimage_top _ _) := by
        rw [Scheme.Hom.appLE_comp_appLE ((vMap ≫ qMap).fiberι s0) (vMap ≫ qMap) ⊤
              (Proj.basicOpen BGrading (bXZ * bTZ2)) (V1Open ⊓ V2Open)
              (le_preimage_top _ _) hV12.le,
            congrArg (fun f : (vMap ≫ qMap).fiber s0 ⟶ Spec (CommRingCat.of R0) =>
              f.appLE ⊤ (V1Open ⊓ V2Open) (le_preimage_top f _)) ((vMap ≫ qMap).fiber_fac s0),
            ← Scheme.Hom.appLE_comp_appLE ((vMap ≫ qMap).fiberToSpecResidueField s0)
              ((Spec (CommRingCat.of R0)).fromSpecResidueField s0) ⊤ ⊤ (V1Open ⊓ V2Open)
              (le_preimage_top _ _) (le_preimage_top _ _),
            ← appTop_eq_appLE_top]
      have hr := congrArg (fun g =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X)) hcomm
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hr
      rw [hr]
      have hfrom0 : (((Spec (CommRingCat.of R0)).fromSpecResidueField s0).appTop).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X) = 0 := by
        have hspec := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
          (CommRingCat.of R0) s0
        have happ : ((Spec (CommRingCat.of R0)).fromSpecResidueField s0).appTop ≫
            (Scheme.ΓSpecIso _).hom =
            (Scheme.ΓSpecIso (CommRingCat.of R0)).hom ≫
              CommRingCat.ofHom (algebraMap R0 s0.asIdeal.ResidueField) ≫
              (Scheme.Spec.residueFieldIso (CommRingCat.of R0) s0).inv := by
          rw [← hspec, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
              Scheme.ΓSpecIso_naturality_assoc]
        have h1 := congrArg (fun g =>
          g.hom ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X)) happ
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at h1
        have hcancel : (Scheme.ΓSpecIso (CommRingCat.of R0)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X) = Polynomial.X := by
          change ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv ≫
            (Scheme.ΓSpecIso (CommRingCat.of R0)).hom).hom Polynomial.X = _
          simp
        rw [hcancel, algebraMap_X_eq_zero_s0, map_zero] at h1
        have h2 := congrArg (Scheme.ΓSpecIso _).inv.hom h1
        have hcancel2 : (Scheme.ΓSpecIso _).inv.hom ((Scheme.ΓSpecIso _).hom.hom
            ((((Spec (CommRingCat.of R0)).fromSpecResidueField s0).appTop).hom
              ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X))) =
            (((Spec (CommRingCat.of R0)).fromSpecResidueField s0).appTop).hom
              ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom Polynomial.X) := by
          change ((Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv).hom _ = _; simp
        rw [hcancel2, map_zero] at h2
        exact h2
      rw [hfrom0, map_zero]
    rw [hzero_t, zero_mul]
  have hcompat : TopCat.Presheaf.IsCompatible ((vMap ≫ qMap).fiber s0).sheaf.1 Ucov sf := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · change (((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (inf_le_left : V1Open ⊓ V2Open ≤ V1Open)).op).hom s1 =
        (((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (inf_le_right : V1Open ⊓ V2Open ≤ V2Open)).op).hom 0
      rw [map_zero]
      exact hs1_zero
    · change (((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (inf_le_left : V2Open ⊓ V1Open ≤ V2Open)).op).hom 0 =
        (((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (inf_le_right : V2Open ⊓ V1Open ≤ V1Open)).op).hom s1
      rw [map_zero]
      have hsymm : V2Open ⊓ V1Open = V1Open ⊓ V2Open := inf_comm _ _
      have := congrArg (fun g => (((vMap ≫ qMap).fiber s0).presheaf.map (eqToHom hsymm).op).hom g)
        hs1_zero
      rw [map_zero] at this
      rw [← this]
      change (((vMap ≫ qMap).fiber s0).presheaf.map _ ≫
          ((vMap ≫ qMap).fiber s0).presheaf.map _).hom s1 =
        (((vMap ≫ qMap).fiber s0).presheaf.map _).hom s1
      rw [← Functor.map_comp]; rfl
    · rfl
  have hiUV : ∀ i : Fin 2, Ucov i ⟶ WsOpen := fun i =>
    match i with
    | 0 => homOfLE (WsOpen_eq ▸ le_sup_left)
    | 1 => homOfLE (WsOpen_eq ▸ le_sup_right)
  have hcov : WsOpen ≤ iSup Ucov := by
    rw [WsOpen_eq]
    exact sup_le (le_iSup Ucov (0 : Fin 2)) (le_iSup Ucov (1 : Fin 2))
  obtain ⟨h, hh, _⟩ :=
    ((vMap ≫ qMap).fiber s0).sheaf.existsUnique_gluing' Ucov WsOpen hiUV hcov sf hcompat
  refine ⟨h, ?_⟩
  rw [← evalV1L3_res h]
  have hh0 : (((vMap ≫ qMap).fiber s0).presheaf.map
      (homOfLE (WsOpen_eq ▸ le_sup_left : V1Open ≤ WsOpen)).op).hom h = s1 := hh 0
  rw [hh0]
  exact evalV1L3_fiberι_awayToSection y2OverXZ

/-- For every section `g ∈ Γ(XScheme, WOpen)`,
`(evalWsL3 ((p.fiberι s0).app WOpen g)).c2.coeff 1 = 0`. -/
lemma evalWsL3_resMap_c2_eq_zero (g : Γ(XScheme, WOpen)) :
    (evalWsL3 (((vMap ≫ qMap).fiberι s0).app WOpen g)).c2.coeff 1 = 0 := by
  let e1 := Proj.basicOpenIsoAway BGrading bXZ bXZ_mem Nat.zero_lt_one
  let e2 := Proj.basicOpenIsoAway BGrading bTZ2 bTZ2_mem Nat.zero_lt_one
  let e12 := Proj.basicOpenIsoAway BGrading (bXZ * bTZ2)
    (SetLike.mul_mem_graded bXZ_mem bTZ2_mem) (by omega)
  have hle1 : Proj.basicOpen BGrading bXZ ≤ WOpen := by
    change Proj.basicOpen BGrading bXZ ≤ vMap ⁻¹ᵁ Proj.basicOpen AGrading Z
    rw [vMap_preimage_basicOpen_Z]; exact le_sup_left
  have hle2 : Proj.basicOpen BGrading bTZ2 ≤ WOpen := by
    change Proj.basicOpen BGrading bTZ2 ≤ vMap ⁻¹ᵁ Proj.basicOpen AGrading Z
    rw [vMap_preimage_basicOpen_Z]; exact le_sup_right
  let z1 : Away BGrading bXZ := e1.inv.hom ((XScheme.presheaf.map (homOfLE hle1).op).hom g)
  let z2 : Away BGrading bTZ2 := e2.inv.hom ((XScheme.presheaf.map (homOfLE hle2).op).hom g)
  have hz_compat : awayMap BGrading bTZ2_mem rfl z1 =
      awayMap BGrading bXZ_mem (mul_comm _ _) z2 := by
    apply (show Function.Injective e12.hom.hom from fun u v huv => by
      have := congrArg e12.inv.hom huv
      simpa using this)
    have hnat1 := congrArg (fun f => f.hom z1)
      (Proj.awayMap_awayToSection BGrading bTZ2_mem (f := bXZ) (x := bXZ * bTZ2) rfl)
    have hnat2 := congrArg (fun f => f.hom z2)
      (Proj.awayMap_awayToSection BGrading bXZ_mem (f := bTZ2) (x := bXZ * bTZ2) (mul_comm _ _))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at hnat1 hnat2
    change (Proj.awayToSection BGrading (bXZ * bTZ2)).hom _ =
      (Proj.awayToSection BGrading (bXZ * bTZ2)).hom _
    rw [hnat1, hnat2]
    have hz1 : (Proj.awayToSection BGrading bXZ).hom z1 =
        (XScheme.presheaf.map (homOfLE hle1).op).hom g := by
      have hh : e1.hom = Proj.awayToSection BGrading bXZ := rfl
      rw [← hh]; change (e1.inv ≫ e1.hom).hom _ = _; simp
    have hz2 : (Proj.awayToSection BGrading bTZ2).hom z2 =
        (XScheme.presheaf.map (homOfLE hle2).op).hom g := by
      have hh : e2.hom = Proj.awayToSection BGrading bTZ2 := rfl
      rw [← hh]; change (e2.inv ≫ e2.hom).hom _ = _; simp
    rw [hz1, hz2]
    change (XScheme.presheaf.map _ ≫ XScheme.presheaf.map _).hom g =
      (XScheme.presheaf.map _ ≫ XScheme.presheaf.map _).hom g
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have heval : evalWsL3 ((((vMap ≫ qMap).fiberι s0).app WOpen).hom g) = phi1Away z1 := by
    rw [← evalV1L3_res]
    have hnat : ((vMap ≫ qMap).fiberι s0).app WOpen ≫
        ((vMap ≫ qMap).fiber s0).presheaf.map
          (homOfLE (WsOpen_eq ▸ le_sup_left : V1Open ≤ WsOpen)).op =
        XScheme.presheaf.map (homOfLE hle1).op ≫
        ((vMap ≫ qMap).fiberι s0).app (Proj.basicOpen BGrading bXZ) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map,
          Scheme.Hom.map_appLE]
    have hg1 := congrArg (fun f => f.hom g) hnat
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hg1
    rw [hg1]
    have hz1 : (XScheme.presheaf.map (homOfLE hle1).op).hom g =
        (Proj.awayToSection BGrading bXZ).hom z1 := by
      have hh : e1.hom = Proj.awayToSection BGrading bXZ := rfl
      rw [← hh]; change _ = (e1.inv ≫ e1.hom).hom _; simp
    rw [hz1]
    exact evalV1L3_fiberι_awayToSection z1
  rw [heval]
  exact phi1Away_c2_eq_zero_of_compat z1 z2 hz_compat

lemma evalWsL3_fibMap (hle : WsOpen ≤ ((vMap ≫ qMap).fiberToSpecResidueField s0) ⁻¹ᵁ ⊤)
    (c : (Spec (CommRingCat.of R0)).residueField s0) :
    evalWsL3 (((Scheme.ΓSpecIso _).inv ≫
      ((vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ WsOpen hle).hom c) =
      L3.ofQ (kappa0ToQ c) := by
  unfold evalWsL3
  have hcomp : (Scheme.ΓSpecIso _).inv ≫
      ((vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ WsOpen hle ≫
      tauL3.appLE WsOpen ⊤ tauL3_preimage_Ws ≫
      (Scheme.ΓSpecIso (CommRingCat.of L3)).hom =
      kappa0Hom ≫ CommRingCat.ofHom L3.ofQ := by
    have hcomp2 : ((vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ WsOpen hle ≫
        tauL3.appLE WsOpen ⊤ tauL3_preimage_Ws =
        (tauL3 ≫ (vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ ⊤
          (le_preimage_top _ _) :=
      Scheme.Hom.appLE_comp_appLE tauL3 ((vMap ≫ qMap).fiberToSpecResidueField s0) ⊤ WsOpen ⊤
        hle tauL3_preimage_Ws
    rw [reassoc_of% hcomp2]
    have htau : (tauL3 ≫ (vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ ⊤
        (le_preimage_top _ _) =
        (Spec.map (kappa0Hom ≫ CommRingCat.ofHom L3.ofQ)).appTop := by
      have h1 := congrArg (fun f : Spec (CommRingCat.of L3) ⟶
          Spec ((Spec (CommRingCat.of R0)).residueField s0) =>
          f.appLE ⊤ ⊤ (le_preimage_top f ⊤)) tauL3_comp_fiberToSpec
      exact h1.trans (appTop_eq_appLE_top _).symm
    rw [htau, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => g.hom c) hcomp

end Obstruction

end Mo371296Proof

section FinalDisproof

open CategoryTheory AlgebraicGeometry Mo371296Proof Mo371296Proof.CubicRing
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371296.main) := by
  intro hmain
  have hbij := hmain ℚ XScheme YScheme vMap qMap vMap_birational s0
    (Proj.basicOpen AGrading Z) (Proj.isAffineOpen_basicOpen AGrading Z Z_mem Nat.zero_lt_one)
  obtain ⟨h, hh⟩ := exists_glued_witness
  obtain ⟨u, hu⟩ := hbij.2 h
  -- Prove (evalWsL3 (baseChangeMap0 vMap qMap s0 (D₊ Z) u)).c2.coeff 1 = 0 for all u
  have hzero : (evalWsL3 (OMA.S_mo_371296.baseChangeMap0 vMap qMap s0
      (Proj.basicOpen AGrading Z) u)).c2.coeff 1 = 0 := by
    clear hu
    let _ : Algebra Γ(OMA.S_mo_371296.A1 ℚ, ⊤) Γ(XScheme, WOpen) :=
      ((vMap ≫ qMap).appLE ⊤ WOpen le_top).hom.toAlgebra
    let _ : Algebra Γ(OMA.S_mo_371296.A1 ℚ, ⊤)
        ((OMA.S_mo_371296.A1 ℚ).residueField s0) :=
      (((OMA.S_mo_371296.A1 ℚ).fromSpecResidueField s0).appTop ≫
        (Scheme.ΓSpecIso ((OMA.S_mo_371296.A1 ℚ).residueField s0)).hom).hom.toAlgebra
    induction u using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul g c =>
      have htmul : OMA.S_mo_371296.baseChangeMap0 vMap qMap s0
          (Proj.basicOpen AGrading Z) (g ⊗ₜ c) =
          (((vMap ≫ qMap).fiberι s0).app WOpen).hom g *
            (((Scheme.ΓSpecIso _).inv ≫
              ((vMap ≫ qMap).fiberToSpecResidueField s0).appLE ⊤ WsOpen
                (le_preimage_top _ _)).hom c) := by
        simp [OMA.S_mo_371296.baseChangeMap0]
      rw [htmul, map_mul, evalWsL3_fibMap]
      have hmul_c2 : (evalWsL3 ((((vMap ≫ qMap).fiberι s0).app WOpen).hom g) *
          L3.ofQ (kappa0ToQ c)).c2 =
          (evalWsL3 ((((vMap ≫ qMap).fiberι s0).app WOpen).hom g)).c2 *
            LaurentPolynomial.C (kappa0ToQ c) := by
        simp [L3.ofQ, L3.ofLPu]
      rw [hmul_c2, mul_comm, coeff_C_mul_LP, evalWsL3_resMap_c2_eq_zero, mul_zero]
    | add x y hx hy =>
      simp only [map_add, L3.add_c2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
        add_zero]
  rw [hu, hh, phi1Away_y2OverXZ_coeff] at hzero
  norm_num at hzero

end FinalDisproof
