import OMAStatements.S_mo_307940
import Mathlib

open OMA.S_mo_307940 

theorem OMA.solution : type_of% @OMA.S_mo_307940.main := by
  intro a b c ha hb hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg ha hb, mul_nonneg hb hc,
    mul_nonneg ha hc, mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg (a + b - 2 * c), sq_nonneg (a + c - 2 * b),
    sq_nonneg (b + c - 2 * a), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]
