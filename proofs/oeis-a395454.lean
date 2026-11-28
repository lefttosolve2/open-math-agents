import OMAStatements.S_oeis_a395454
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
# OEIS A395454: the stated recurrence fails from n = 2; the corrected form

The entry (revision 30) states, for the row polynomials P(n) in t with rows
numbered from 0: P(n) = (n - 2*t + n*t - 2)*P(n-1) + (t - t^2)*P'(n-1)
+ t*(2*n-4)*P(n-2). From the entry's own definition, P(0) = 1, P(1) = 0,
P(2) = 2t and P(3) = 6t + 2t^2, as in the rows shown in the entry.
The smallest failure is n = 2: the right side is 0, while P(2) = 2t (at
t = 1: 2 against 0). At n = 3 the right side is 4t, while P(3) = 6t + 2t^2
(at t = 1: 8 against 4). For every n >= 3 the coefficients of t differ by
(n-1)!, so no later starting index repairs the formula.
Corrected form: with rows numbered from 1, Q(n) = P(n-1), the stated
coefficients hold for n >= 3; equivalently, for n >= 2,
P(n) = (n-1)*(1+t)*P(n-1) + (t - t^2)*P'(n-1) + 2*(n-1)*t*P(n-2).
It follows from the recurrence of the second-order Eulerian numbers A201637
through the exponential generating function of the rows. At t = 1 it gives
the row sum recurrence S(n) = 2*(n-1)*(S(n-1) + S(n-2)) of A053871, the row
sums named in the entry.
-/

open Polynomial
open scoped BigOperators
open OMA.S_oeis_a395454

private theorem rowPolynomial_zero : rowPolynomial 0 = 1 := by
  norm_num [rowPolynomial, triangle, signedBinomial, eulerian2, Finset.sum_range_succ, Nat.choose]

private theorem rowPolynomial_one : rowPolynomial 1 = 0 := by
  norm_num [rowPolynomial, triangle, signedBinomial, eulerian2, Finset.sum_range_succ, Nat.choose]

private theorem rowPolynomial_two : rowPolynomial 2 = C 2 * X := by
  norm_num [rowPolynomial, triangle, signedBinomial, eulerian2, Finset.sum_range_succ, Nat.choose]

private theorem rowPolynomial_three : rowPolynomial 3 = C 6 * X + C 2 * X ^ 2 := by
  norm_num [rowPolynomial, triangle, signedBinomial, eulerian2, Finset.sum_range_succ, Nat.choose]

private theorem counterexample_two : rowPolynomial 2 ≠ recurrenceRHS 2 := by
  intro h
  have hEval := congrArg (Polynomial.eval (1 : ℤ)) h
  norm_num [recurrenceRHS, rowPolynomial_two, rowPolynomial_one, rowPolynomial_zero] at hEval

private theorem counterexample_three : rowPolynomial 3 ≠ recurrenceRHS 3 := by
  intro h
  have hEval := congrArg (Polynomial.eval (1 : ℤ)) h
  norm_num [recurrenceRHS, rowPolynomial_three, rowPolynomial_two, rowPolynomial_one] at hEval

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395454.main) := by
  intro h
  exact counterexample_three (h 3 (by decide))
