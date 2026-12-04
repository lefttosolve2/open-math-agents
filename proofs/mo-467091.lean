import OMAStatements.S_mo_467091

namespace OMA.P_mo_467091

open OMA.S_mo_467091

theorem solution : ∀ k : Fin 4,
    ((Finset.univ : Finset (Fin 3 → Fin 3)).filter
      (fun p => Function.Injective p ∧ inversions p = k.val)).card =
        if k.val = 0 ∨ k.val = 3 then 1 else 2 := by
  decide

end OMA.P_mo_467091

theorem OMA.solution : type_of% @OMA.S_mo_467091.main := OMA.P_mo_467091.solution
