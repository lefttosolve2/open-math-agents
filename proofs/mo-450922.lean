import OMAStatements.S_mo_450922

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  exact fun n => catalan_eq_centralBinom_div n
