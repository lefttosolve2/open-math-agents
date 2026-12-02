import Mathlib

/-!
# A347834: the Collatz conjecture as a covering of the odd numbers

`%N A347834`: "An array A of the positive odd numbers, read by antidiagonals upwards, giving the
present triangle T."

The array is given by the formula section of the entry:

* `A(k, 0) = 2*(k + floor(k/3)) - 1 = A047529(k)`, the positive odd numbers `{1, 3, 7} mod 8`,
* `A(k, n) = 4*A(k, n-1) + 1` for `n >= 1`, equivalently `A(k, n) = ((3*A(k,0) + 1)*4^n - 1)/3`.

The entry's `%C` states the conjecture:

"The Collatz conjecture can be reduced to the conjecture that in this rooted and directed tree
CTodd each positive odd number appears as a label once, that is, all entries of the array A
appear."

So every positive odd number occurs as exactly one array entry `A(k, n)` with `k >= 1`, `n >= 0`.

Source: https://oeis.org/A347834
-/

namespace OMA.S_oeis_a347834

/-- The array `A` of A347834: row `k >= 1` starts at the positive odd numbers congruent to
`1, 3` or `7` modulo `8`, and each later entry is `4` times the previous one plus `1`. -/
def A (k n : ℕ) : ℕ :=
  match n with
  | 0 => 2 * (k + k / 3) - 1
  | n + 1 => 4 * A k n + 1

/-- A347834: every positive odd number appears as a label of the tree CTodd exactly once, i.e.
as exactly one entry `A(k, n)`, `k >= 1`, `n >= 0`. -/
theorem main :
    ∀ m : ℕ, Odd m → ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ A p.1 p.2 = m := by
  sorry

end OMA.S_oeis_a347834
