import OMAStatements.S_mo_282120

namespace OMA.P_mo_282120

open OMA.S_mo_282120

theorem solution : type_of% @OMA.S_mo_282120.main := by
  refine ⟨by decide, by decide, by decide, by decide, ⟨(1, 0, 0), (0, 1, 0), by decide⟩⟩

end OMA.P_mo_282120

theorem OMA.solution : type_of% @OMA.S_mo_282120.main :=
  OMA.P_mo_282120.solution
