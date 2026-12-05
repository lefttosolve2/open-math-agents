import OMAStatements.S_mo_187801

namespace OMA.P_mo_187801

open OMA.S_mo_187801

theorem solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [onCurve]


end OMA.P_mo_187801

theorem OMA.solution : type_of% @OMA.S_mo_187801.main :=
  OMA.P_mo_187801.solution
