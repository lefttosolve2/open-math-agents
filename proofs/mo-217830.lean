import OMAStatements.S_mo_217830

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by rw [← h, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul] at h1
  norm_num at h1
  linarith
