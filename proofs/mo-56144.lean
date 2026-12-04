import OMAStatements.S_mo_56144
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
