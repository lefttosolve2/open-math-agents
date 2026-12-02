import OMAStatements.S_mo_262346

 theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  dsimp only
  refine ⟨Matrix.PosSemidef.one.submatrix block, ?_, ?_, ?_⟩
  · exact ((1 : Matrix (Fin q) (Fin q) ℝ).rank_submatrix_le block block).trans
      (by simpa using (Matrix.rank_le_width (1 : Matrix (Fin q) (Fin q) ℝ)))
  · intro i
    simp [Matrix.submatrix_apply]
  · intro i j hij
    simp [Matrix.submatrix_apply, Matrix.one_apply, hij]