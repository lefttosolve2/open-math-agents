import OMAStatements.S_mo_226852
import Mathlib

/-!
Proof of mo-226852. Write `P = (X - x_k) Q` with `Q = ∏_{j ≠ k} (X - x_j)`. Then
`P'(x_k) = Q(x_k)` and `P''(x_k) = 2 Q'(x_k)`. By the product rule
`Q'(x_k) = ∑_{l ≠ k} ∏_{j ≠ k, l} (x_k - x_j)`, and each summand is `Q(x_k) / (x_k - x_l)`
because the `x_j` are distinct.
-/

open OMA.S_mo_226852 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  classical
  intro n x hx k
  set s := Finset.univ.erase k with hs
  have hP : ∏ j, (X - C (x j)) = (X - C (x k)) * ∏ j ∈ s, (X - C (x j)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  set Q := ∏ j ∈ s, (X - C (x j)) with hQ
  rw [hP]
  have hQ' : (derivative Q).eval (x k) = ∑ l ∈ s, ∏ j ∈ s.erase l, (x k - x j) := by
    rw [hQ, derivative_prod_finset, eval_finset_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [eval_prod]
  have hQl : ∀ l ∈ s, Q.eval (x k) = (x k - x l) * ∏ j ∈ s.erase l, (x k - x j) := by
    intro l hl
    rw [hQ, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase s (fun j => x k - x j) hl).symm
  have hd2 : (derivative (derivative ((X - C (x k)) * Q))).eval (x k) =
      2 * (derivative Q).eval (x k) := by
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero, eval_one]
    ring
  have hd1 : (derivative ((X - C (x k)) * Q)).eval (x k) = Q.eval (x k) := by
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [hd2, hd1, hQ', mul_assoc]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : x k - x l ≠ 0 := by
    have : l ≠ k := Finset.ne_of_mem_erase hl
    exact sub_ne_zero.2 fun h => this (hx h).symm
  rw [hQl l hl]
  field_simp
