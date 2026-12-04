import OMAStatements.S_mo_365106

namespace OMA.P_mo_365106

open OMA.S_mo_365106

theorem solution :
    let X : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,1,0,0]
    let Y : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,0,1,0]
    X ^ 2 = Y ^ 2 ∧ X ^ 2 ≠ 0 ∧ X * Y = 0 ∧ Y * X = 0 ∧ X ^ 3 = 0 ∧ Y ^ 3 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h30 := congr_fun (congr_fun h 3) 0
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four] at h30
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

end OMA.P_mo_365106

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := OMA.P_mo_365106.solution
