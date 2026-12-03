import OMAStatements.S_arxiv_2405_04331

namespace OMA.P_arxiv_2405_04331
open OMA.S_arxiv_2405_04331

theorem solution : ∀ Y : PlaneMatrix, Y.trace = 0 →
    J * Y + rotTwo.transpose * J * Y * rotTwo + rotFour.transpose * J * Y * rotFour =
      (3 * (J * Y).trace / 2) • (1 : PlaneMatrix) := by
  intro Y hY
  have htr : Y 0 0 + Y 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag] using hY
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [J, rotTwo, rotFour, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag]
    ring_nf
    rw [hsq]
    linarith

end OMA.P_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := OMA.P_arxiv_2405_04331.solution
