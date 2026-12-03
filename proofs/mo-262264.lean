import OMAStatements.S_mo_262264

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  exact (norm_sum_le _ _).trans_eq (by simp [Complex.norm_exp_ofReal_mul_I])
