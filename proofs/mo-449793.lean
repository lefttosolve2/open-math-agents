import OMAStatements.S_mo_449793

namespace OMA.P_mo_449793

theorem solution : type_of% @OMA.S_mo_449793.main := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) := (finTwoArrowEquiv Bool).symm
  constructor
  · rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, finTwoArrowEquiv]
    norm_num
  · rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, finTwoArrowEquiv]
    norm_num

end OMA.P_mo_449793

theorem OMA.solution : type_of% @OMA.S_mo_449793.main :=
  OMA.P_mo_449793.solution
