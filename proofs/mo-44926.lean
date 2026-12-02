import OMAStatements.S_mo_44926

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  have hmul : A * A.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simpa [Matrix.IsHadamard] using hA.2
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at hdet
  exact hdet
