import OMAStatements.S_mo_376639
import Mathlib

open Polynomial OMA.S_mo_376639

set_option maxHeartbeats 4000000 in
private theorem detE6 (x : ℤ[X]) :
    Matrix.det !![x - 2, 1, 0, 0, 0, 0; 1, x - 2, 1, 0, 0, 0; 0, 1, x - 2, 1, 0, 1;
      0, 0, 1, x - 2, 1, 0; 0, 0, 0, 1, x - 2, 0; 0, 0, 1, 0, 0, x - 2] =
      (x - 1) * (x - 3) * (x ^ 4 - 8 * x ^ 3 + 20 * x ^ 2 - 16 * x + 1) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

private theorem charZ :
    cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  have h : cartanE6.charmatrix = !![X - 2, 1, 0, 0, 0, 0; 1, X - 2, 1, 0, 0, 0;
      0, 1, X - 2, 1, 0, 1; 0, 0, 1, X - 2, 1, 0; 0, 0, 0, 1, X - 2, 0;
      0, 0, 1, 0, 0, X - 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix_apply, cartanE6]
  rw [Matrix.charpoly, h, detE6]

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  refine ⟨charZ, ?_⟩
  rw [Matrix.charpoly_map, charZ]
  have s0 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have s2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : √3 ≤ 2 := by nlinarith
  have ha : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by linarith)
  have hb : √(2 - √3) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  have hab : √(2 + √3) ^ 2 * √(2 - √3) ^ 2 = 1 := by rw [ha, hb]; nlinarith
  have ha' : C (√(2 + √3)) ^ 2 = 2 + C √3 := by rw [← C_pow, ha, C_add, map_ofNat]
  have hb' : C (√(2 - √3)) ^ 2 = 2 - C √3 := by rw [← C_pow, hb, C_sub, map_ofNat]
  have hab' : C (√(2 + √3)) ^ 2 * C (√(2 - √3)) ^ 2 = 1 := by
    rw [← C_pow, ← C_pow, ← C_mul, hab, C_1]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, C_sub, C_add, C_1, C_ofNat]
  linear_combination (X - 1) * (X - 3) * ((X - 2) ^ 2 * ha' + (X - 2) ^ 2 * hb' - hab')
