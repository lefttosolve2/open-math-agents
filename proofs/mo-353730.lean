import OMAStatements.S_mo_353730
open MeasureTheory ProbabilityTheory
open OMA.S_mo_353730

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · simp
  · simp
  · intro ω
    simp only [X, Eigenvalues, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1
    funext i
    fin_cases i <;> simp [pow_two, Complex.conj_ofReal]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · have h : Swap ≠ (1 : Mat) := by
      intro e
      have t := congrArg (fun M : Mat => M 0 0) e
      simpa [Swap] using t
    simp [h]
