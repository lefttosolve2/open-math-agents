import OMAStatements.S_mo_476334

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply] at h
  rw [h, ArithmeticFunction.one_apply_ne (by omega)]
