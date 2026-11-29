import OMAStatements.S_mo_311206
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_311206.main := by
  intro K _ S
  have hq : (∏ a ∈ S, (X - C a) : K[X]).Monic := monic_prod_X_sub_C (fun a => a) S
  have hroot : ∀ x ∈ S, (∏ a ∈ S, (X - C a) : K[X]).eval x = 0 := by
    intro x hx
    rw [eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have hdeg : (∏ a ∈ S, (X - C a) : K[X]).natDegree = S.card := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp
  refine ⟨(∏ a ∈ S, (X - C a)) ^ 2, pow_ne_zero 2 hq.ne_zero, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact le_of_eq (by rw [hq.natDegree_pow, hdeg])
  · rw [eval_pow, hroot x hx]
    simp
  · rw [derivative_sq, eval_mul, eval_mul, hroot x hx]
    simp
