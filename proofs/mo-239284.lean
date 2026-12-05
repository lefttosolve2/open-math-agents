import OMAStatements.S_mo_239284

namespace OMA.P_mo_239284

open OMA.S_mo_239284
open Polynomial

theorem solution : type_of% @OMA.S_mo_239284.main := by
  exact ⟨by ring, by omega, by omega⟩


end OMA.P_mo_239284

theorem OMA.solution : type_of% @OMA.S_mo_239284.main :=
  OMA.P_mo_239284.solution
