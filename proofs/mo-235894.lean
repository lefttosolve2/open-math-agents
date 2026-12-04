import OMAStatements.S_mo_235894

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  simp only [eval_finsetSum, eval_mul, eval_C, T_real_cos, Int.cast_natCast]