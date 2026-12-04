import OMAStatements.S_mo_337585

namespace OMA.P_mo_337585
open OMA.S_mo_337585

theorem solution : ∃ t s : Equiv.Perm (Fin 3), t^2=1 ∧ t≠1 ∧ t*s≠s*t := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_, ?_, ?_⟩ <;> decide

end OMA.P_mo_337585

theorem OMA.solution : type_of% @OMA.S_mo_337585.main := OMA.P_mo_337585.solution
