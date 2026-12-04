import OMAStatements.S_mo_301361

namespace OMA.P_mo_301361

open OMA.S_mo_301361

theorem solution : Matrix.det (boundary.transpose * boundary) = 3 ∧
    ((Finset.univ : Finset (Fin 3)).powerset.filter (fun s => s.card = 2)).card = 3 := by
  decide

end OMA.P_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := OMA.P_mo_301361.solution
