import OMAStatements.S_mo_239063

namespace OMA.P_mo_239063

theorem solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [Derivation.leibniz_pow]
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  rw [nsmul_eq_mul, hp, zero_mul]

end OMA.P_mo_239063

theorem OMA.solution : type_of% @OMA.S_mo_239063.main :=
  OMA.P_mo_239063.solution
