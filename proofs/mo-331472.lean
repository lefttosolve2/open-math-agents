import OMAStatements.S_mo_331472
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, fun σ => ?_, fun t => ?_⟩
  · unfold OMA.S_mo_331472.divisorPolynomial
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · simp [OMA.S_mo_331472.divisorPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
