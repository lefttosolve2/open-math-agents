import OMAStatements.S_mo_280195

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280195.main := by
  intro n hn k t d hd
  have hdeg : ((X + C k) ^ n : ℝ[X]).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    refine (Polynomial.degree_le_natDegree).trans_lt ?_
    rw [Polynomial.natDegree_pow_X_add_C, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have key := Lagrange.eq_interpolate (s := Finset.univ) (v := d) (hd.injOn) hdeg
  have h := congrArg (eval t) key
  simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finset_sum,
    eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_pow, eval_add] at h
  rw [add_comm k t, h]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (d i) k]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [div_eq_inv_mul]
