import OMAStatements.S_mo_425763

theorem OMA.solution : type_of% @OMA.S_mo_425763.main := fun n =>
  ⟨(MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).trans (Subalgebra.equivOfEq _ _ rfl)⟩
