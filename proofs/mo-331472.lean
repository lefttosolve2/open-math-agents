import OMAStatements.S_mo_331472

open scoped BigOperators
open OMA.S_mo_331472

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  unfold divisorPolynomial
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (z i)
  · intro σ
    exact Fintype.prod_bijective σ σ.bijective _ _ (fun _ => rfl)
  · intro t
    rw [Polynomial.eval_prod]
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
