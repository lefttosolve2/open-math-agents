import OMAStatements.S_mo_105002

theorem OMA.solution : type_of% @OMA.S_mo_105002.main :=
  fun _ _ _ _ I => MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
