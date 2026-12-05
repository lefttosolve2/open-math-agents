import OMAStatements.S_mo_269421

namespace OMA.P_mo_269421

theorem solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_three]

end OMA.P_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main :=
  OMA.P_mo_269421.solution
