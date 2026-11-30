import OMAStatements.S_mo_311206
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311206.main := by
  intro K _ S
  set q : K[X] := ∏ x ∈ S, (X - C x) with hq
  have hm : q.Monic := monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  have hd : q.natDegree = S.card := by
    rw [hq, natDegree_finsetProd_X_sub_C_eq_card]
  have hroot : ∀ x ∈ S, q.eval x = 0 := by
    intro x hx
    rw [hq, eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  refine ⟨q ^ 2, pow_ne_zero _ hm.ne_zero, ?_, ?_⟩
  · rw [natDegree_pow, hd]
  · intro x hx
    refine ⟨by simp [hroot x hx], ?_⟩
    simp [derivative_pow, hroot x hx]
