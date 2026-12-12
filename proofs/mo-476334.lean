import OMAStatements.S_mo_476334

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := fun n hn => by
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne (by omega : n ≠ 1)] using
    congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
