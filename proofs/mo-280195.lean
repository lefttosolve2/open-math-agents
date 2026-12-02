import OMAStatements.S_mo_280195
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280195.main := by
  intro n hn k t d hd
  have hinj : Set.InjOn d (Finset.univ : Finset (Fin (n + 1))) := hd.injOn
  have hdeg : ((X + C k) ^ n : ℝ[X]).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have : ((X + C k) ^ n : ℝ[X]).natDegree = n := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    rw [degree_eq_natDegree (pow_ne_zero _ (X_add_C_ne_zero k)), this]
    exact_mod_cast Nat.lt_succ_self n
  have h := Lagrange.eq_interpolate_of_eval_eq (f := ((X + C k) ^ n : ℝ[X])) (s := Finset.univ) (v := d)
    (r := fun i => (k + d i) ^ n) hinj hdeg (by intro i _; simp [add_comm])
  have h2 := congrArg (Polynomial.eval t) h
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h2
  simp only [eval_pow, eval_add, eval_X, eval_C, eval_mul, Lagrange.basis, eval_prod,
    Lagrange.basisDivisor, eval_sub] at h2
  rw [add_comm t k] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_inv_mul]

