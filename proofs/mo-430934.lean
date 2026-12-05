import OMAStatements.S_mo_430934

namespace OMA.P_mo_430934

open OMA.S_mo_430934

theorem solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    simp [hankel, Matrix.det_fin_three]
    ring
  · simp [hankel, Matrix.det_fin_three]

end OMA.P_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main :=
  OMA.P_mo_430934.solution
