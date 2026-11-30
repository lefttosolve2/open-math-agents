import OMAStatements.S_mo_280195
import Mathlib

-- (k + X)^n has degree n < n + 1 = number of distinct nodes, so it equals its Lagrange
-- interpolant (Mathlib Lagrange.eq_interpolate); evaluate both sides at t.

theorem OMA.solution : type_of% @OMA.S_mo_280195.main := by
  intro n _ k t d hd
  have hnat : ((Polynomial.C k + Polynomial.X) ^ n : Polynomial ℝ).natDegree ≤ n := by
    compute_degree
  have hdeg : ((Polynomial.C k + Polynomial.X) ^ n : Polynomial ℝ).degree <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hnat).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have key := congrArg (Polynomial.eval t)
    (Lagrange.eq_interpolate (s := Finset.univ) (v := d) hd.injOn hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub] at key
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_inv_mul]
