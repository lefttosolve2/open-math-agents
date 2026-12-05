import OMAStatements.S_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s h1 h2
  have hz := riemannZeta_pos_of_one_lt h1
  have hre : 0 < (riemannZeta (s : ℂ)).re := (Complex.pos_iff.mp hz).1
  exact mul_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hre
