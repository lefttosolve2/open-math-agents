import OMAStatements.S_mo_332709
import Mathlib

namespace OMA.MO332709

open Matrix

def mkA (c1 c2 ca cb cba : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![c1, 0, cb; ca, c2, cba; 0, 0, c2]

lemma mkA_mul (x1 x2 xa xb xba y1 y2 ya yb yba : ℂ) :
    mkA x1 x2 xa xb xba * mkA y1 y2 ya yb yba = mkA (x1 * y1) (x2 * y2) (xa * y1 + x2 * ya)
      (x1 * yb + xb * y2) (xa * yb + x2 * yba + xba * y2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkA, Matrix.mul_apply, Fin.sum_univ_three]

lemma mkA_add (x1 x2 xa xb xba y1 y2 ya yb yba : ℂ) :
    mkA x1 x2 xa xb xba + mkA y1 y2 ya yb yba = mkA (x1 + y1) (x2 + y2) (xa + ya)
      (xb + yb) (xba + yba) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkA]

lemma mkA_smul (c x1 x2 xa xb xba : ℂ) :
    c • mkA x1 x2 xa xb xba = mkA (c * x1) (c * x2) (c * xa) (c * xb) (c * xba) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkA]

def SA : Subalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M | ∃ c1 c2 ca cb cba : ℂ, M = mkA c1 c2 ca cb cba}
  mul_mem' := by
    rintro _ _ ⟨x1, x2, xa, xb, xba, rfl⟩ ⟨y1, y2, ya, yb, yba, rfl⟩
    exact ⟨_, _, _, _, _, mkA_mul x1 x2 xa xb xba y1 y2 ya yb yba⟩
  add_mem' := by
    rintro _ _ ⟨x1, x2, xa, xb, xba, rfl⟩ ⟨y1, y2, ya, yb, yba, rfl⟩
    exact ⟨_, _, _, _, _, mkA_add x1 x2 xa xb xba y1 y2 ya yb yba⟩
  algebraMap_mem' := fun c => ⟨c, c, 0, 0, 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkA, Algebra.algebraMap_eq_smul_one]⟩

def eA (c1 c2 ca cb cba : ℂ) : SA := ⟨mkA c1 c2 ca cb cba, c1, c2, ca, cb, cba, rfl⟩

lemma eA_mul (x1 x2 xa xb xba y1 y2 ya yb yba : ℂ) :
    eA x1 x2 xa xb xba * eA y1 y2 ya yb yba = eA (x1 * y1) (x2 * y2) (xa * y1 + x2 * ya)
      (x1 * yb + xb * y2) (xa * yb + x2 * yba + xba * y2) :=
  Subtype.ext (mkA_mul x1 x2 xa xb xba y1 y2 ya yb yba)

lemma eA_zero : eA 0 0 0 0 0 = 0 := Subtype.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eA, mkA])

lemma eA_decomp (x1 x2 xa xb xba : ℂ) : eA x1 x2 xa xb xba = x1 • eA 1 0 0 0 0 +
    x2 • eA 0 1 0 0 0 + xa • eA 0 0 1 0 0 + xb • eA 0 0 0 1 0 + xba • eA 0 0 0 0 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [eA, mkA])

lemma eA_10 (c1 c2 ca cb cba : ℂ) : (eA c1 c2 ca cb cba : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = ca := by
  simp [eA, mkA]

lemma eA_02 (c1 c2 ca cb cba : ℂ) : (eA c1 c2 ca cb cba : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = cb := by
  simp [eA, mkA]

lemma eA_12 (c1 c2 ca cb cba : ℂ) : (eA c1 c2 ca cb cba : Matrix (Fin 3) (Fin 3) ℂ) 1 2 = cba := by
  simp [eA, mkA]

lemma SA_cases (x : SA) : ∃ c1 c2 ca cb cba : ℂ, x = eA c1 c2 ca cb cba := by
  obtain ⟨_, c1, c2, ca, cb, cba, h⟩ := x
  exact ⟨c1, c2, ca, cb, cba, Subtype.ext h⟩

def mkB (c1 c2 ca cb : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![c1, 0, 0, 0; 0, c1, 0, cb; ca, 0, c2, 0; 0, 0, 0, c2]

lemma mkB_mul (x1 x2 xa xb y1 y2 ya yb : ℂ) :
    mkB x1 x2 xa xb * mkB y1 y2 ya yb = mkB (x1 * y1) (x2 * y2) (xa * y1 + x2 * ya)
      (x1 * yb + xb * y2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkB, Matrix.mul_apply, Fin.sum_univ_four]

lemma mkB_add (x1 x2 xa xb y1 y2 ya yb : ℂ) :
    mkB x1 x2 xa xb + mkB y1 y2 ya yb = mkB (x1 + y1) (x2 + y2) (xa + ya) (xb + yb) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkB]

def SB : Subalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {M | ∃ c1 c2 ca cb : ℂ, M = mkB c1 c2 ca cb}
  mul_mem' := by
    rintro _ _ ⟨x1, x2, xa, xb, rfl⟩ ⟨y1, y2, ya, yb, rfl⟩
    exact ⟨_, _, _, _, mkB_mul x1 x2 xa xb y1 y2 ya yb⟩
  add_mem' := by
    rintro _ _ ⟨x1, x2, xa, xb, rfl⟩ ⟨y1, y2, ya, yb, rfl⟩
    exact ⟨_, _, _, _, mkB_add x1 x2 xa xb y1 y2 ya yb⟩
  algebraMap_mem' := fun c => ⟨c, c, 0, 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkB, Algebra.algebraMap_eq_smul_one]⟩

def eB (c1 c2 ca cb : ℂ) : SB := ⟨mkB c1 c2 ca cb, c1, c2, ca, cb, rfl⟩

lemma eB_mul (x1 x2 xa xb y1 y2 ya yb : ℂ) :
    eB x1 x2 xa xb * eB y1 y2 ya yb = eB (x1 * y1) (x2 * y2) (xa * y1 + x2 * ya)
      (x1 * yb + xb * y2) :=
  Subtype.ext (mkB_mul x1 x2 xa xb y1 y2 ya yb)

lemma eB_zero : eB 0 0 0 0 = 0 := Subtype.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eB, mkB])

lemma SB_cases (x : SB) : ∃ c1 c2 ca cb : ℂ, x = eB c1 c2 ca cb := by
  obtain ⟨_, c1, c2, ca, cb, h⟩ := x
  exact ⟨c1, c2, ca, cb, Subtype.ext h⟩

/-- The quotient map `A → A/(ba) = B`. -/
def θ : SA →ₙₐ[ℂ] SB where
  toFun x := eB ((x : Matrix (Fin 3) (Fin 3) ℂ) 0 0) ((x : Matrix (Fin 3) (Fin 3) ℂ) 1 1)
    ((x : Matrix (Fin 3) (Fin 3) ℂ) 1 0) ((x : Matrix (Fin 3) (Fin 3) ℂ) 0 2)
  map_smul' c x := by
    obtain ⟨c1, c2, ca, cb, cba, rfl⟩ := SA_cases x
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [eA, eB, mkA, mkB]
  map_zero' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [eB, mkB]
  map_add' x y := by
    obtain ⟨x1, x2, xa, xb, xba, rfl⟩ := SA_cases x
    obtain ⟨y1, y2, ya, yb, yba, rfl⟩ := SA_cases y
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [eA, eB, mkA, mkB]
  map_mul' x y := by
    obtain ⟨x1, x2, xa, xb, xba, rfl⟩ := SA_cases x
    obtain ⟨y1, y2, ya, yb, yba, rfl⟩ := SA_cases y
    rw [eA_mul, eB_mul]
    simp [eA, mkA]

lemma θ_eA (c1 c2 ca cb cba : ℂ) : θ (eA c1 c2 ca cb cba) = eB c1 c2 ca cb := by
  simp [θ, eA, mkA]


open OMA.S_mo_332709 in
lemma SA_wa :
    letI : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
    WeaklyAmenable SA := by
  letI : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
  intro D hD
  have r00 : D (eA 1 0 0 0 0) (eA 1 0 0 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 1 0 0 0 0) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r01 : D (eA 1 0 0 0 0) (eA 0 1 0 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 1 0 0 0 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r02 : D (eA 1 0 0 0 0) (eA 0 0 1 0 0) = (1) * D (eA 0 0 1 0 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 0 0 1 0 0) (eA 1 0 0 0 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r03 : D (eA 1 0 0 0 0) (eA 0 0 0 1 0) = (1) * D (eA 0 0 0 1 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 1 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r04 : D (eA 1 0 0 0 0) (eA 0 0 0 0 1) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 1 0 0 0 0) (eA 0 0 0 0 1)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r10 : D (eA 0 1 0 0 0) (eA 1 0 0 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 1 0 0 0) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r11 : D (eA 0 1 0 0 0) (eA 0 1 0 0 0) = 0 := by
    have h0 := hD (eA 0 1 0 0 0) (eA 0 1 0 0 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r12 : D (eA 0 1 0 0 0) (eA 0 0 1 0 0) = (-1) * D (eA 0 0 1 0 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 0 0 1 0 0) (eA 0 1 0 0 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r13 : D (eA 0 1 0 0 0) (eA 0 0 0 1 0) = (-1) * D (eA 0 0 0 1 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 0 1 0 0 0) (eA 0 0 0 1 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r14 : D (eA 0 1 0 0 0) (eA 0 0 0 0 1) = 0 := by
    have h0 := hD (eA 0 1 0 0 0) (eA 0 1 0 0 0) (eA 0 0 0 0 1)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r20 : D (eA 0 0 1 0 0) (eA 1 0 0 0 0) = (-1) * D (eA 0 0 1 0 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 1 0 0) (eA 1 0 0 0 0)
    have h1 := hD (eA 0 0 1 0 0) (eA 1 0 0 0 0) (eA 0 1 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0 h1
    linear_combination (-1) * h0 + (1) * h1
  have r22 : D (eA 0 0 1 0 0) (eA 0 0 1 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 1 0 0) (eA 0 0 1 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r23 : D (eA 0 0 1 0 0) (eA 0 0 0 1 0) = (-1) * D (eA 0 0 0 1 0) (eA 0 0 1 0 0) := by
    have h0 := hD (eA 0 0 0 1 0) (eA 0 0 1 0 0) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r24 : D (eA 0 0 1 0 0) (eA 0 0 0 0 1) = 0 := by
    have h0 := hD (eA 0 0 1 0 0) (eA 1 0 0 0 0) (eA 0 0 0 0 1)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r30 : D (eA 0 0 0 1 0) (eA 1 0 0 0 0) = (-1) * D (eA 0 0 0 1 0) (eA 0 1 0 0 0) := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 1 0) (eA 0 1 0 0 0)
    have h1 := hD (eA 0 0 0 1 0) (eA 1 0 0 0 0) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0 h1
    linear_combination (1) * h0 + (-1) * h1
  have r33 : D (eA 0 0 0 1 0) (eA 0 0 0 1 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 1 0) (eA 0 0 0 1 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r34 : D (eA 0 0 0 1 0) (eA 0 0 0 0 1) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 1 0) (eA 0 0 0 0 1)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r40 : D (eA 0 0 0 0 1) (eA 1 0 0 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 0 1) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r41 : D (eA 0 0 0 0 1) (eA 0 1 0 0 0) = 0 := by
    have h0 := hD (eA 0 0 1 0 0) (eA 0 0 0 1 0) (eA 0 1 0 0 0)
    have h1 := hD (eA 0 0 0 1 0) (eA 0 0 1 0 0) (eA 1 0 0 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0 h1
    linear_combination (1) * h0 + (-1) * h1
  have r42 : D (eA 0 0 0 0 1) (eA 0 0 1 0 0) = 0 := by
    have h0 := hD (eA 1 0 0 0 0) (eA 0 0 0 0 1) (eA 0 0 1 0 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (-1) * h0
  have r43 : D (eA 0 0 0 0 1) (eA 0 0 0 1 0) = 0 := by
    have h0 := hD (eA 0 0 1 0 0) (eA 0 0 0 1 0) (eA 0 0 0 1 0)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  have r44 : D (eA 0 0 0 0 1) (eA 0 0 0 0 1) = 0 := by
    have h0 := hD (eA 0 0 1 0 0) (eA 0 0 0 1 0) (eA 0 0 0 0 1)
    simp only [eA_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, eA_zero, map_zero, ContinuousLinearMap.zero_apply] at h0
    linear_combination (1) * h0
  let fl : SA →ₗ[ℂ] ℂ :=
    { toFun := fun z => (z : Matrix (Fin 3) (Fin 3) ℂ) 1 0 * D (eA 0 0 1 0 0) (eA 0 1 0 0 0)
        - (z : Matrix (Fin 3) (Fin 3) ℂ) 0 2 * D (eA 0 0 0 1 0) (eA 0 1 0 0 0)
        + (z : Matrix (Fin 3) (Fin 3) ℂ) 1 2 * D (eA 0 0 0 1 0) (eA 0 0 1 0 0)
      map_add' := by intro x y; simp; ring
      map_smul' := by intro c x; simp; ring }
  refine ⟨LinearMap.toContinuousLinearMap fl, fun a x => ?_⟩
  obtain ⟨a1, a2, aa, ab, aba, rfl⟩ := SA_cases a
  obtain ⟨x1, x2, xa, xb, xba, rfl⟩ := SA_cases x
  rw [eA_mul, eA_mul]
  simp only [LinearMap.coe_toContinuousLinearMap', fl, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [eA_10, eA_02, eA_12]
  rw [eA_decomp a1 a2 aa ab aba, eA_decomp x1 x2 xa xb xba]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  linear_combination (a1 * x1) * r00 + (a1 * x2) * r01 + (a1 * xa) * r02 + (a1 * xb) * r03 + (a1 * xba) * r04 + (a2 * x1) * r10 + (a2 * x2) * r11 + (a2 * xa) * r12 + (a2 * xb) * r13 + (a2 * xba) * r14 + (aa * x1) * r20 + (aa * xa) * r22 + (aa * xb) * r23 + (aa * xba) * r24 + (ab * x1) * r30 + (ab * xb) * r33 + (ab * xba) * r34 + (aba * x1) * r40 + (aba * x2) * r41 + (aba * xa) * r42 + (aba * xb) * r43 + (aba * xba) * r44


open OMA.S_mo_332709 in
lemma SB_not_wa :
    letI : NormedRing (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedAlgebra
    ¬ WeaklyAmenable SB := by
  letI : NormedRing (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedAlgebra
  intro hWA
  let Lin : SB →ₗ[ℂ] SB →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
    (fun x y => (x : Matrix (Fin 4) (Fin 4) ℂ) 1 3 * (y : Matrix (Fin 4) (Fin 4) ℂ) 2 0
      - (x : Matrix (Fin 4) (Fin 4) ℂ) 2 0 * (y : Matrix (Fin 4) (Fin 4) ℂ) 1 3)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)
  obtain ⟨f, hf⟩ := hWA (LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap).toLinearMap ∘ₗ Lin)) (by
    intro a b x
    obtain ⟨a1, a2, aa, ab, rfl⟩ := SB_cases a
    obtain ⟨b1, b2, ba, bb, rfl⟩ := SB_cases b
    obtain ⟨x1, x2, xa, xb, rfl⟩ := SB_cases x
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Lin, LinearMap.mk₂_apply]
    rw [eB_mul, eB_mul, eB_mul]
    simp [eB, mkB]
    ring)
  have h1 := hf (eB 0 0 0 1) (eB 0 0 1 0)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Lin, LinearMap.mk₂_apply] at h1
  rw [eB_mul, eB_mul] at h1
  simp [eB, mkB] at h1

end OMA.MO332709

open OMA.MO332709 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332709.main) := by
  intro h
  letI : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedRing (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedAlgebra
  letI iA : NormedRing SA := inferInstance
  letI iB : NormedRing SB := inferInstance
  letI : TopologicalSpace SA := (PseudoMetricSpace.toUniformSpace : UniformSpace SA).toTopologicalSpace
  letI : TopologicalSpace SB := (PseudoMetricSpace.toUniformSpace : UniformSpace SB).toTopologicalSpace
  exact SB_not_wa (@h SA SB _ _ _ _ _ _ _ _ _ _ θ
    (LinearMap.continuous_of_finiteDimensional
      ({ toFun := θ, map_add' := map_add θ, map_smul' := map_smul θ } : SA →ₗ[ℂ] SB))
    (Function.Surjective.denseRange (fun y => by
      obtain ⟨c1, c2, ca, cb, rfl⟩ := SB_cases y
      exact ⟨eA c1 c2 ca cb 0, θ_eA c1 c2 ca cb 0⟩))
    SA_wa)
