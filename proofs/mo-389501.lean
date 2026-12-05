import OMAStatements.S_mo_389501

namespace OMA.P_mo_389501

open OMA.S_mo_389501

theorem solution : type_of% @OMA.S_mo_389501.main := by
  dsimp only
  intro h
  norm_num [om, qs, qa, qmul, qc] at h

end OMA.P_mo_389501

theorem OMA.solution : type_of% @OMA.S_mo_389501.main :=
  OMA.P_mo_389501.solution
