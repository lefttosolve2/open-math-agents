import OMAStatements.S_mo_394639

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := fun p hp f hf => by
  have := Fact.mk hp
  have := Fact.mk hf
  unfold OMA.S_mo_394639.polyWilsonProduct
  convert FiniteField.prod_univ_units_id_eq_neg_one (K := AdjoinRoot f)
