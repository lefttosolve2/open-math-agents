import OMAStatements.S_mse_2049871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2049871.main := by
  intro a b c
  first
    | exact (Polynomial.card_roots' _).trans Polynomial.natDegree_quadratic_le
    | exact (Polynomial.card_roots' _).trans (by compute_degree)
