import OMAStatements.S_mo_239063

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A inst char D x
  rw [D.leibniz_pow]
  simp [nsmul_eq_mul, CharP.cast_eq_zero A p]