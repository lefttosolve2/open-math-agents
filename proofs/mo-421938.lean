import OMAStatements.S_mo_421938

namespace OMA.P_mo_421938

theorem solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  refine ⟨by simp, ?_⟩
  apply div_pos
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  · exact Real.sqrt_pos.mpr (by positivity)

end OMA.P_mo_421938

theorem OMA.solution : type_of% @OMA.S_mo_421938.main :=
  OMA.P_mo_421938.solution
