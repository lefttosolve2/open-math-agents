import OMAStatements.S_mo_509120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  subst hM
  have z33 : N 3 3 = 0 := by
    have e := congrFun (congrFun h4 0) 3
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have z43 : N 4 3 = 0 := by
    have e := congrFun (congrFun h4 0) 4
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have z34 : N 3 4 = 0 := by
    have e := congrFun (congrFun h4 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have z44 : N 4 4 = 0 := by
    have e := congrFun (congrFun h4 1) 4
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have a0 : N 0 0 + N 2 0 = 0 := by
    have e := congrFun (congrFun h3 3) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have b0 : N 1 0 + N 2 0 = 0 := by
    have e := congrFun (congrFun h3 4) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have a1 : N 0 1 + N 2 1 = 0 := by
    have e := congrFun (congrFun h3 3) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have b1 : N 1 1 + N 2 1 = 0 := by
    have e := congrFun (congrFun h3 4) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have a2 : N 0 2 + N 2 2 = 0 := by
    have e := congrFun (congrFun h3 3) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have b2 : N 1 2 + N 2 2 = 0 := by
    have e := congrFun (congrFun h3 4) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have c00 : N 0 0 = 0 := by
    have e := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 0 3 * a0 + N 0 4 * b0
  have c01 : N 0 1 = 0 := by
    have e := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 0 3 * a1 + N 0 4 * b1
  have c02 : N 0 2 = 0 := by
    have e := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 0 3 * a2 + N 0 4 * b2
  have c10 : N 1 0 = 0 := by
    have e := congrFun (congrFun h2 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 1 3 * a0 + N 1 4 * b0
  have c11 : N 1 1 = 0 := by
    have e := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 1 3 * a1 + N 1 4 * b1
  have c12 : N 1 2 = 0 := by
    have e := congrFun (congrFun h2 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 1 3 * a2 + N 1 4 * b2
  have c20 : N 2 0 = 0 := by
    have e := congrFun (congrFun h2 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 2 3 * a0 + N 2 4 * b0
  have c21 : N 2 1 = 0 := by
    have e := congrFun (congrFun h2 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 2 3 * a1 + N 2 4 * b1
  have c22 : N 2 2 = 0 := by
    have e := congrFun (congrFun h2 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 2 3 * a2 + N 2 4 * b2
  have c30 : N 3 0 = 0 := by
    have e := congrFun (congrFun h2 3) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 3 3 * a0 + N 3 4 * b0
  have c31 : N 3 1 = 0 := by
    have e := congrFun (congrFun h2 3) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 3 3 * a1 + N 3 4 * b1
  have c32 : N 3 2 = 0 := by
    have e := congrFun (congrFun h2 3) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 3 3 * a2 + N 3 4 * b2
  have c40 : N 4 0 = 0 := by
    have e := congrFun (congrFun h2 4) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 4 3 * a0 + N 4 4 * b0
  have c41 : N 4 1 = 0 := by
    have e := congrFun (congrFun h2 4) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 4 3 * a1 + N 4 4 * b1
  have c42 : N 4 2 = 0 := by
    have e := congrFun (congrFun h2 4) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linear_combination -e + N 4 3 * a2 + N 4 4 * b2
  have s1 : N 0 1 = N 1 0 := by
    have e := congrFun (congrFun h4 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have s2 : N 0 3 + N 0 4 = N 2 3 := by
    have e := congrFun (congrFun h4 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have s3 : N 1 3 + N 1 4 = N 2 4 := by
    have e := congrFun (congrFun h4 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have m1 : N 0 3 + N 2 3 = 1 := by
    have e := congrFun (congrFun h1 3) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have m2 : N 0 4 + N 2 4 = 0 := by
    have e := congrFun (congrFun h1 3) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have m3 : N 1 3 + N 2 3 = 0 := by
    have e := congrFun (congrFun h1 4) 0
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have m4 : N 1 4 + N 2 4 = 1 := by
    have e := congrFun (congrFun h1 4) 1
    simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.vecMul, dotProduct] at e
    linarith
  have hs : ∑ i, ∑ j, N i j = 4 / 3 := by
    simp only [Fin.sum_univ_five]
    linarith [z33, z34, z43, z44, c00, c01, c02, c10, c11, c12, c20, c21, c22, c30, c31, c32, c40, c41, c42, s1, s2, s3, m1, m2, m3, m4]
  refine ⟨hs, ?_⟩
  rintro ⟨k, hk⟩
  rw [hs] at hk
  have h5 : ((4 : ℤ) : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast; linarith
  have h6 : (4 : ℤ) = 3 * k := by exact_mod_cast h5
  omega
