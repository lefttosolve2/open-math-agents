import Mathlib

/-!
# A232802: Number of solution pairs (x,y) for x <= 11 such that x! + n = y^2
(Brocard-Ramanujan Diophantine equation) is soluble over the integers

Source: https://oeis.org/A232802
Credit: @synrize

The entry A232802 records, for each n, the number of integer pairs (x, y) with x <= 11 such that
x! + n = y^2.  Its second comment (Georg Fischer, Nov 27 2020) records the open problem that this
entry is attached to:

  For n = 1 the number of solutions and arbitrary x is Brocard's problem, and it is conjectured -
  but verified only in the range x <= 10^12 - that there are 3 solution pairs (x,y):
  (4,5), (5,11), (7,71).

This is Brocard's problem: solve n! + 1 = m^2 over the integers.  The source states the conjecture
in the form that the solution set has exactly three elements, listed explicitly.

Reading of the source (conventions made explicit):
* The equation is `x! + 1 = y^2` (the case n = 1 of `x! + n = y^2`).
* `x` is a nonnegative integer: the factorial `x!` is only defined there, and the source counts
  the admissible `x` up to a bound (x <= 11 in the sequence, arbitrary here).
* `y` is an integer in the source; since `y^2` is the same for `y` and `-y` and the source lists
  the three pairs with the positive value of `y`, we take `y : ℕ`.  This is the standard reading
  of Brocard's problem and matches the source's count of exactly 3 solution pairs.
* The conjecture is unbounded: `x` is not restricted by `10^12`; that number only records how far
  the conjecture has been verified.

Faithful content: the only solutions of `x! + 1 = y^2` in natural numbers `x`, `y` are
`(4, 5)`, `(5, 11)` and `(7, 71)` (indeed 4! + 1 = 25 = 5^2, 5! + 1 = 121 = 11^2 and
7! + 1 = 5041 = 71^2).
-/

namespace OMA.S_oeis_a232802

/-- Brocard's problem, as recorded in OEIS A232802 (comment of Georg Fischer, Nov 27 2020):
the only solution pairs `(x, y)` of `x! + 1 = y^2` are `(4, 5)`, `(5, 11)` and `(7, 71)`. -/
theorem main :
    ∀ x y : ℕ, x.factorial + 1 = y ^ 2 →
      (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 11) ∨ (x = 7 ∧ y = 71) := by
  sorry

end OMA.S_oeis_a232802
