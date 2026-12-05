import OMAStatements.S_mo_460923

open Matrix Polynomial OMA.S_mo_460923

set_option maxHeartbeats 500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : Mat 2 := !![0, -2; 1 / 2, 0]
  let v : Fin 2 → ℝ := ![2, 1 / 2]
  let M : Mat 2 := diagonal v
  have hA : A.det = 1 := by norm_num [A, Matrix.det_fin_two]
  have hM : InSymmetricSpace M := by
    constructor
    · apply Matrix.posDef_diagonal_iff.mpr
      intro i
      fin_cases i <;> norm_num [v]
    · norm_num [M, Matrix.det_diagonal, Fin.prod_univ_two, v]
  have hfix : A * M * A.transpose = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, M, v, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul_diagonal]
  have hMove : A * 1 * A.transpose = diagonal (![4, 1 / 4] : Fin 2 → ℝ) := by
    rw [mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul_diagonal]
  have hzero : distance M M = 0 := by
    have hu : IsUnit M.det := hM.2 ▸ isUnit_one
    rw [distance, Matrix.nonsing_inv_mul _ hu, Matrix.charpoly_one]
    rw [← Polynomial.C_1, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp [Multiset.map_nsmul, two_nsmul]
  have hpos : 0 < distance 1 (A * 1 * A.transpose) := by
    rw [hMove, distance, inv_one, one_mul, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have hne (x : ℝ) : X - C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
    rw [Polynomial.roots_mul (mul_ne_zero (hne _) (hne _))]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.map_singleton,
      Multiset.sum_add, Multiset.sum_singleton]
    have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    exact div_pos (Real.sqrt_pos.2 (by positivity)) (by norm_num)
  have hineq := h 2 A M hA hM
  rw [hfix, hzero] at hineq
  exact (not_lt_of_ge hineq) hpos
