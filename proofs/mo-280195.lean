import OMAStatements.S_mo_280195
import Mathlib

-- Lagrange interpolation of the degree n polynomial (X + k)^n at the n+1 distinct
-- nodes d i reproduces it exactly; evaluate at t.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280195.main := by
  intro n _ k t d hd
  have hdeg : ((X + C k : ℝ[X]) ^ n).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [degree_pow, degree_X_add_C, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.lt_succ_self n
  have hP := Lagrange.eq_interpolate (s := Finset.univ) (v := d) (f := (X + C k : ℝ[X]) ^ n)
    hd.injOn hdeg
  have h := congrArg (eval t) hP
  rw [Lagrange.interpolate_apply] at h
  simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_add, eval_X, Lagrange.basis,
    eval_prod, Lagrange.basisDivisor, eval_sub] at h
  rw [add_comm k t, h]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (d i) k]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [div_eq_inv_mul]
