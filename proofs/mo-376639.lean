import OMAStatements.S_mo_376639

namespace OMA.X_mo_376639

open Polynomial OMA.S_mo_376639

set_option maxHeartbeats 4000000 in
theorem cp : cartanE6.charpoly =
    (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  rw [Matrix.charpoly]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, cartanE6,
    Matrix.diagonal_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem quartic :
    (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X]) =
      (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
        (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ha : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  have hb : √(2 - √3) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  have ha' : (C √(2 + √3)) ^ 2 = 2 + C √3 := by
    rw [← C_pow, ha, C_add, C_ofNat]
  have hb' : (C √(2 - √3)) ^ 2 = 2 - C √3 := by
    rw [← C_pow, hb, C_sub, C_ofNat]
  have h3' : (C √3) ^ 2 = 3 := by
    rw [← C_pow, h3, C_ofNat]
  simp only [C_sub, C_add, C_ofNat]
  linear_combination ((X - 2) ^ 2 - (C √(2 - √3)) ^ 2) * ha' +
    ((X - 2) ^ 2 - 2 - C √3) * hb' + h3'

theorem X_main :
    cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) ∧
      (cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  refine ⟨cp, ?_⟩
  rw [Matrix.charpoly_map, cp]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat]
  rw [show (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X]) =
      (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X]) from rfl, quartic]
  simp only [C_1]
  ring

end OMA.X_mo_376639

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := OMA.X_mo_376639.X_main
