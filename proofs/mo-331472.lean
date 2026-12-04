import OMAStatements.S_mo_331472

namespace OMA.P_mo_331472

open OMA.S_mo_331472

theorem solution : ∀ (n : ℕ) (z : Fin n → ℂ),
    (divisorPolynomial z).Monic ∧
    (∀ σ : Equiv.Perm (Fin n), divisorPolynomial (z ∘ σ) = divisorPolynomial z) ∧
    (∀ t : ℂ, (divisorPolynomial z).eval t = 0 ↔ ∃ i, t = z i) := by
  intro n z
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  · intro σ
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  · intro t
    simp [divisorPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end OMA.P_mo_331472

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := OMA.P_mo_331472.solution
