import OMAStatements.S_mo_360350

namespace OMA.P_mo_360350

theorem solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨LinearMap.pi fun _ => LinearMap.id, LinearMap.proj 0, ?_⟩
  ext x
  simp

end OMA.P_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main :=
  OMA.P_mo_360350.solution
