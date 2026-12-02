import OMAStatements.S_mo_226852

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  set s := Finset.univ.erase k with hs
  set Q : ℂ[X] := ∏ j ∈ s, (X - C (x j)) with hQ
  have hsplit : ∏ j, (X - C (x j)) = (X - C (x k)) * Q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  rw [hsplit]
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hQ' : (derivative Q).eval (x k) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (x k - x j) := by
    rw [hQ, derivative_prod_finset, eval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [eval_prod]
  have h2 : ∀ i ∈ s, (∏ j ∈ s.erase i, (x k - x j)) =
      Q.eval (x k) * (1 / (x k - x i)) := by
    intro i hi
    have hne : x k - x i ≠ 0 := by
      intro h
      have := hx (sub_eq_zero.mp h)
      rw [hs, Finset.mem_erase] at hi
      exact hi.1 this.symm
    rw [hQ, eval_prod, ← Finset.mul_prod_erase s _ hi]
    simp only [eval_sub, eval_X, eval_C]
    field_simp
  have hS : (∑ i ∈ s, ∏ j ∈ s.erase i, (x k - x j)) =
      Q.eval (x k) * ∑ j ∈ s, 1 / (x k - x j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl h2
  rw [hQ', hS]
  ring
