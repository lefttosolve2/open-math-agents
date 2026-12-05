import OMAStatements.S_mo_396878
import Mathlib

open OMA.S_mo_396878

private lemma mul_ok (x y : H) : qmul x y = x*y := by
  ext <;> simp [qmul, sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  refine ⟨mul_ok, ?_⟩
  intro a b c d
  constructor
  · intro h
    have hj := congrArg (fun z : H => z.imJ) h
    have hk := congrArg (fun z : H => z.imK) h
    have hc := congrArg (fun z : H => z.re) h
    have hi := congrArg (fun z : H => z.imI) h
    simp [examplePoly, qmul, cplx, qi, qj, qk] at hj hk hc hi
    change 0 - 0 + 0 + b = 0 at hj
    change 0 - 0 + 0 + a = 0 at hk
    change -c - (c*a + -(d*b)) + -a + 0 = 0 at hc
    change d - (c*b + d*a) + -b + 0 = 0 at hi
    simp at hj hk
    simp_all only [mul_zero, zero_add, add_zero, neg_zero, sub_zero, neg_eq_zero, and_self] 
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [examplePoly, qmul, cplx, qi, qj, qk]
    change (0 : H) - 0 + 0 + 0 = 0
    simp
