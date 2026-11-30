import OMAStatements.S_mo_314096

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314096.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hA : A.transpose * A = A * A.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : A + A.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPt : P.transpose = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hpos := h 2 A hA (hzero ▸ Matrix.PosSemidef.zero) P hP hPt
  have hvec := hpos.dotProduct_mulVec_nonneg (fun _ => 1)
  norm_num [A, P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at hvec
