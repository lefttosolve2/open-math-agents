import OMAStatements.S_mo_217830
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have hd : A.det = (-A).det := by
    calc A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [h]
  rw [Matrix.det_neg] at hd
  simp only [Fintype.card_fin, pow_add, pow_mul, even_two, Even.neg_one_pow, one_pow,
    pow_one, one_mul] at hd
  linarith