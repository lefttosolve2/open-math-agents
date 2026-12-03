import OMAStatements.S_mo_331472
open OMA.S_mo_331472

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  constructor
  · exact Polynomial.monic_prod_X_sub_C z Finset.univ
  constructor
  · intro σ
    unfold divisorPolynomial
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    simp [divisorPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]