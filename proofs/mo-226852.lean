import OMAStatements.S_mo_226852
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  set s := Finset.univ.erase k with hs
  set Q : ℂ[X] := ∏ j ∈ s, (X - C (x j)) with hQ
  have hP : (∏ j, (X - C (x j))) = (X - C (x k)) * Q := by
    rw [hQ, hs]
    exact (Finset.mul_prod_erase _ (fun j => X - C (x j)) (Finset.mem_univ k)).symm
  have hne : ∀ j ∈ s, x k - x j ≠ 0 := by
    intro j hj h
    have := hx (sub_eq_zero.mp h)
    rw [hs, Finset.mem_erase] at hj
    exact hj.1 this.symm
  have hQd : (derivative Q).eval (x k) = Q.eval (x k) * ∑ j ∈ s, 1 / (x k - x j) := by
    rw [hQ, derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul, eval_prod, eval_prod]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, mul_one, eval_sub, eval_X, eval_C]
    rw [← Finset.mul_prod_erase s (fun j => x k - x j) hi]
    field_simp [hne i hi]
  rw [hP]
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [hQd]
  ring
