import OMAStatements.S_mo_220938
import Mathlib

/-!
Mathlib already has `(n + 1) * catalan n = centralBinom n` over the natural numbers, and the
central binomial coefficient is `(2 * n).choose n` by definition. Casting to the rationals gives
the statement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h
