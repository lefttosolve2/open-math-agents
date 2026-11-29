import OMAStatements.S_mo_415569
import Mathlib

namespace OMA.P_mo_415569
open OMA.S_mo_415569
open scoped MatrixOrder
open Matrix

/-- The cofactor map is multiplicative. -/
lemma cof_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) : cof (A * B) = cof A * cof B := by
  simp [cof, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

lemma cof_one : cof (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  simp [cof]

/-- The cofactor matrix of a positive definite matrix is positive definite:
it is `det A • (A⁻¹)ᵀ`. -/
lemma cof_posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) : (cof A).PosDef := by
  have hdet : 0 < A.det := hA.det_pos
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]
  have h1 : (A.det • A⁻¹).PosDef := hA.inv.smul hdet
  rw [cof, hadj]
  exact h1.transpose

/-- A positive definite matrix has a positive definite square root. -/
lemma sqrt_posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have h0 : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ A := hA.posSemidef.nonneg
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  rw [hs.posDef_iff_isUnit, CFC.isUnit_sqrt_iff A h0]
  exact hA.isUnit

/-- The square root commutes with the cofactor map on positive definite matrices. -/
lemma sqrt_cof {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    CFC.sqrt (cof A) = cof (CFC.sqrt A) := by
  apply CFC.sqrt_unique
  · rw [← cof_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  · exact (cof_posDef (sqrt_posDef hA)).posSemidef.nonneg

/-- The cross-product matrix of a vector. -/
def crossM (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

/-- The key computation: for symmetric `C` the quadratic form of
`cofPolar (C * C) 1 - cof C` at `x` is a quarter of the squared Frobenius norm of the
commutator of `C` with the cross-product matrix of `x`. -/
lemma middle_form (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : Cᵀ = C) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ ((cofPolar (C * C) 1 - cof C) *ᵥ x) := by
  have h10 : C 1 0 = C 0 1 := by have := congrFun (congrFun hC 0) 1; simpa using this
  have h20 : C 2 0 = C 0 2 := by have := congrFun (congrFun hC 0) 2; simpa using this
  have h21 : C 2 1 = C 1 2 := by have := congrFun (congrFun hC 1) 2; simpa using this
  have key : x ⬝ᵥ ((cofPolar (C * C) 1 - cof C) *ᵥ x)
      = (1 / 4) * ∑ i, ∑ j, ((C * crossM x - crossM x * C) i j) ^ 2 := by
    simp [cofPolar, cof, dotProduct, mulVec, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three, crossM, h10, h20, h21, Matrix.one_apply, Matrix.vecMul]
    ring
  rw [key]
  positivity

lemma cof_transpose (C : Matrix (Fin 3) (Fin 3) ℝ) : (cof C)ᵀ = cof Cᵀ := by
  simp [cof, Matrix.adjugate_transpose]

/-- The middle inequality: `cof C ≤ cofPolar (C * C) 1` for symmetric `C`. -/
lemma middle (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : Cᵀ = C) : cof C ≤ cofPolar (C * C) 1 := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · have hCC : (C * C)ᵀ = C * C := by rw [Matrix.transpose_mul, hC]
    have hCC1 : (C * C + 1)ᵀ = C * C + 1 := by rw [Matrix.transpose_add, hCC, Matrix.transpose_one]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [cofPolar, Matrix.transpose_sub, Matrix.transpose_smul, cof_transpose, hC, hCC,
      hCC1, Matrix.transpose_one]
  · intro x
    have := middle_form C hC x
    simpa using this

/-- Congruence by `cof R` of the polarized cofactor. -/
lemma cofPolar_conj (R X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    cofPolar (R * X * R) (R * Y * R) = cof R * cofPolar X Y * cof R := by
  have h : R * X * R + R * Y * R = R * (X + Y) * R := by
    rw [Matrix.mul_add, Matrix.add_mul]
  simp only [cofPolar, h, cof_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul]

end OMA.P_mo_415569

open OMA.S_mo_415569 OMA.P_mo_415569 in
open scoped MatrixOrder in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_415569.main := by
  intro A B hA hB
  set R := CFC.sqrt B with hR
  have hRpd : R.PosDef := sqrt_posDef hB
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hRpd.isUnit
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  set K := cof R with hKdef
  have hK : CFC.sqrt (cof B) = K := sqrt_cof hB
  have hKpd : K.PosDef := cof_posDef hRpd
  set D := R⁻¹ * A * R⁻¹ with hDdef
  have hRinvH : (R⁻¹)ᴴ = R⁻¹ := hRpd.inv.isHermitian
  have hD : D.PosDef := by
    have := hA.mul_mul_conjTranspose_same (B := R⁻¹) (by
      simp only [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_nonsing_inv_iff, hRpd.isUnit])
    rwa [hRinvH] at this
  have hKinv : K⁻¹ = cof R⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hKdef, ← cof_mul, Matrix.mul_nonsing_inv R hRu, cof_one]
  have h1 : K⁻¹ * cof A * K⁻¹ = cof D := by
    rw [hDdef, cof_mul, cof_mul, hKinv]
  set C := CFC.sqrt D with hCdef
  have hCC : C * C = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have h2 : CFC.sqrt (cof D) = cof C := sqrt_cof hD
  have hG : geomMean (cof A) (cof B) = K * cof C * K := by
    unfold geomMean; rw [hK, h1, h2]
  have hRDR : R * D * R = A := by
    rw [hDdef]
    calc R * (R⁻¹ * A * R⁻¹) * R = (R * R⁻¹) * A * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [Matrix.mul_nonsing_inv R hRu, Matrix.nonsing_inv_mul R hRu, Matrix.one_mul,
        Matrix.mul_one]
  have hP : cofPolar A B = K * cofPolar (C * C) 1 * K := by
    rw [hKdef, ← cofPolar_conj, hCC, hRDR, Matrix.mul_one, hRR]
  have hKs : Kᴴ = K := hKpd.isHermitian
  have hCs : Cᵀ = C := by
    have h := (CFC.sqrt_nonneg D).posSemidef.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  rw [hG, hP, Matrix.le_iff]
  have hm := middle C hCs
  rw [Matrix.le_iff] at hm
  have := hm.mul_mul_conjTranspose_same K
  rw [hKs] at this
  convert this using 1
  simp [Matrix.mul_sub, Matrix.sub_mul]
