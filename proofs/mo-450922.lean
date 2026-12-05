import OMAStatements.S_mo_450922

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  intro n
  rw [← succ_mul_catalan_eq_centralBinom, Nat.mul_div_cancel_left _ n.succ_pos]
