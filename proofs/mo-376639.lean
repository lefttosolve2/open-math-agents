import OMAStatements.S_mo_376639
open Polynomial
open OMA.S_mo_376639
namespace OMAAux_S_mo_376639
lemma cp : cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  have e : cartanE6.charmatrix = !![X - 2, 1, 0, 0, 0, 0;
      1, X - 2, 1, 0, 0, 0;
      0, 1, X - 2, 1, 0, 1;
      0, 0, 1, X - 2, 1, 0;
      0, 0, 0, 1, X - 2, 0;
      0, 0, 1, 0, 0, X - 2] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [cartanE6, Matrix.charmatrix_apply, Matrix.diagonal, map_ofNat]
  rw [Matrix.charpoly, e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring
theorem main_aux :
    cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) ∧
      (cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3)))  := by
  refine ⟨cp, ?_⟩
  rw [Matrix.charpoly_map, cp]
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3le : √(3 : ℝ) ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have ha : √(2 + √3) ^ 2 = 2 + √(3 : ℝ) := Real.sq_sqrt (by positivity)
  have hb : √(2 - √3) ^ 2 = 2 - √(3 : ℝ) := Real.sq_sqrt (by linarith)
  have pair : ∀ r : ℝ, (X - C (2 - r)) * (X - C (2 + r)) = X ^ 2 - 4 * X + C (4 - r ^ 2) := by
    intro r
    simp only [map_sub, map_add, map_pow, map_ofNat]
    ring
  have rhs : (X - C (1 : ℝ)) * (X - C 3) * (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
        (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) =
      (X - C (1 : ℝ)) * (X - C 3) *
        (((X - C (2 - √(2 + √3))) * (X - C (2 + √(2 + √3)))) *
         ((X - C (2 - √(2 - √3))) * (X - C (2 + √(2 - √3))))) := by ring
  rw [rhs, pair, pair, ha, hb]
  have c3 : (C (√(3 : ℝ)) : ℝ[X]) ^ 2 = 3 := by
    rw [← map_pow, h3, map_ofNat]
  simp only [map_sub, map_add, map_ofNat, map_one, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  linear_combination ((X - 1) * (X - 3) : ℝ[X]) * c3
end OMAAux_S_mo_376639

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by exact @OMAAux_S_mo_376639.main_aux
