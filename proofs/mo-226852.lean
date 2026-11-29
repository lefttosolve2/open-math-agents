import OMAStatements.S_mo_226852
import Mathlib

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  have hsplit : ∏ j, (X - C (x j)) = (X - C (x k)) * ∏ j ∈ univ.erase k, (X - C (x j)) :=
    (Finset.mul_prod_erase univ (fun j => X - C (x j)) (mem_univ k)).symm
  rw [hsplit]
  have hQ' : (derivative (∏ j ∈ univ.erase k, (X - C (x j)))).eval (x k) =
      ∑ i ∈ univ.erase k, ∏ j ∈ (univ.erase k).erase i, (x k - x j) := by
    rw [derivative_prod_finset, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_X_sub_C, mul_one, eval_prod]
    simp
  have hQ : (∏ j ∈ univ.erase k, (X - C (x j))).eval (x k) = ∏ j ∈ univ.erase k, (x k - x j) := by
    rw [eval_prod]
    simp
  have key : ∀ i ∈ univ.erase k, (∏ j ∈ (univ.erase k).erase i, (x k - x j)) =
      (∏ j ∈ univ.erase k, (x k - x j)) * (1 / (x k - x i)) := by
    intro i hi
    have hne : x k - x i ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hi) (hx h).symm)
    rw [← Finset.mul_prod_erase (univ.erase k) (fun j => x k - x j) hi]
    field_simp
  simp only [derivative_mul, derivative_X_sub_C, one_mul, map_add, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [hQ', hQ, Finset.sum_congr rfl key, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
