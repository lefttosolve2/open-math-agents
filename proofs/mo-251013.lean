import OMAStatements.S_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s h₁ h₂
  exact mul_neg_of_neg_of_pos
    (Real.log_neg (by linarith) (by linarith)) (riemannZeta_re_pos_of_one_lt h₁)
