import OMAStatements.S_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs ht
  exact mul_neg_of_neg_of_pos
    (Real.log_neg (sub_pos.mpr hs) (by linarith))
    (riemannZeta_re_pos_of_one_lt hs)
