import OMAStatements.S_mo_235894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  simp [Polynomial.eval_finset_sum, Polynomial.Chebyshev.T_real_cos]
