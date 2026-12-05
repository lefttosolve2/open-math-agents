import OMAStatements.S_mo_53952

namespace OMA.P_mo_53952

open OMA.S_mo_53952

theorem solution : type_of% @OMA.S_mo_53952.main :=
  fun _ _ _ _ _ => MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton

end OMA.P_mo_53952

theorem OMA.solution : type_of% @OMA.S_mo_53952.main :=
  OMA.P_mo_53952.solution
