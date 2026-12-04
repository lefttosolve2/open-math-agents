import OMAStatements.S_mo_242219

namespace OMA.P_mo_242219

open OMA.S_mo_242219

theorem solution :
    ((Finset.univ : Finset ((Fin 2 → Bool) → Bool)).filter
      (fun f => ∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y)).card = 6 := by
  decide

end OMA.P_mo_242219

theorem OMA.solution : type_of% @OMA.S_mo_242219.main := OMA.P_mo_242219.solution
