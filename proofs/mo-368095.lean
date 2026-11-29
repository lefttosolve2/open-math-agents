import OMAStatements.S_mo_368095
import Mathlib

open OMA.S_mo_368095

theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  intro K m p _ hp
  rw [← Finset.sum_pow_eq_sum_piAntidiag, hp, one_pow]
