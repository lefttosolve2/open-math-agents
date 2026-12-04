import OMAStatements.S_mo_387097

namespace OMA.P_mo_387097

open OMA.S_mo_387097

theorem solution :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      !![2, 0, 0; 0, 2, Real.sqrt 3 / 4; 0, 0, Real.sqrt 2]
    Matrix.trace (Matrix.transpose A * A) ≠ 1^2 + 2^2 + (Real.sqrt 8)^2 := by
  dsimp only
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  intro h
  nlinarith

end OMA.P_mo_387097

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := OMA.P_mo_387097.solution
