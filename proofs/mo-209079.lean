import OMAStatements.S_mo_209079

theorem OMA.solution : type_of% @OMA.S_mo_209079.main := by
  exact fun _ _ _ _ I => MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
