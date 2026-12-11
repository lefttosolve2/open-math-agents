import OMAStatements.S_mo_425763

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_425763.main := by
  intro n
  have heq : symmetricSubalgebra (Fin n) ℂ = OMA.S_mo_425763.invariants n := by
    ext φ
    rfl
  exact ⟨(esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).trans (Subalgebra.equivOfEq _ _ heq)⟩
