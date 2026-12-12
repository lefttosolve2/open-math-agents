import OMAStatements.S_mo_43925
import Mathlib

open MvPolynomial OMA.S_mo_43925

private lemma alg {K : Type*} [Field K] (h2 : (2 : K) = 0) (x y : K) :
    (x ^ 5 + y ^ 5 + x * y + (x * y) ^ 2 = 0 ∧
      5 * x ^ 4 + y + 2 * (x * y * y) = 0 ∧ 5 * y ^ 4 + x + 2 * (x * y * x) = 0) ↔
    (x = 0 ∧ y = 0 ∨ x ^ 5 = 1 ∧ y = x ^ 4) := by
  constructor
  · grind
  · grind

theorem OMA.solution : type_of% @OMA.S_mo_43925.main := by
  intro K _ _ p
  simpa [f, pderiv_X] using alg CharTwo.two_eq_zero (p 0) (p 1)
