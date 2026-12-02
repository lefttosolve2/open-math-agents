import OMAStatements.S_mo_307940
import Mathlib

/-!
Proof of mo-307940: `(a + b + c)³ - 27abc` is a nonnegative combination of
`a (b - c)²`, `b (c - a)²`, `c (a - b)²` and `(a + b + c)((a - b)² + (b - c)² + (c - a)²)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307940.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
    mul_nonneg (mul_nonneg ha hb) hc]
