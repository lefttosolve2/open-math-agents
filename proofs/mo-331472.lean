import OMAStatements.S_mo_331472

open OMA.S_mo_331472 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i)), ?_, ?_⟩
  · intro σ
    exact Equiv.prod_comp σ (fun i => X - C (z i))
  · intro t
    simp [divisorPolynomial, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
