import Mathlib

/-!
# OEIS A327035

An unbounded sequence consisting solely of Fibonacci numbers such that for any four consecutive
terms, the maximum is the sum of the two minimum terms.

Conjecture: the sequence of the entry has these properties. The entry gives it by the initial
terms `1, 1, 0, 1, 1, 1` and the recurrence `a(n) = a(n-3) + a(n-6)` (its programs), equivalently
by the generating function `(x^5 + x + 1) / (1 - x^3 - x^6)`.

Source: https://oeis.org/A327035

Statement fix: an earlier version stated only `0 ≤ a n` for a natural number `a n`, which holds
for every sequence. Here the three properties in the name of the entry are stated.
-/

namespace OMA.S_oeis_a327035

/-- The sequence of the entry: initial terms `1, 1, 0, 1, 1, 1`, then `a(n) = a(n-3) + a(n-6)`. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | n + 6 => a (n + 3) + a n

/-- Among `w, x, y, z`, the largest equals the sum of the two smallest. -/
def MaxIsSumOfTwoMin (w x y z : ℕ) : Prop :=
  let l := List.insertionSort (· ≤ ·) [w, x, y, z]
  l[3]! = l[0]! + l[1]!

theorem main :
    (∀ n, ∃ k, a n = Nat.fib k) ∧ (∀ B, ∃ n, B < a n) ∧
      ∀ n, MaxIsSumOfTwoMin (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  sorry

end OMA.S_oeis_a327035
