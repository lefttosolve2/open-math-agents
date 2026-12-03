import OMAStatements.S_mo_235894

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
  simp
