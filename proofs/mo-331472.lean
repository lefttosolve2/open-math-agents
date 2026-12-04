import OMAStatements.S_mo_331472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_331472.divisorPolynomial
    exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  · intro σ
    unfold OMA.S_mo_331472.divisorPolynomial
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    unfold OMA.S_mo_331472.divisorPolynomial
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, -, hi⟩
      refine ⟨i, ?_⟩
      simpa [sub_eq_zero] using hi
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, by simp⟩
