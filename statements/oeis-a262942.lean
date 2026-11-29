import Mathlib

/-!
# OEIS A262942: greedy permutation avoiding arithmetic progressions at equally spaced positions

Source: https://oeis.org/A262942
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A262942 is the sequence of positive integers where each term is chosen as small as possible
subject to the conditions that no three terms `a(j), a(j+k), a(j+2k)` (for any `j` and `k`)
form an arithmetic progression (in any order) and that no term repeats
(`1, 2, 4, 5, 8, 3, 7, 6, 10, 11, 14, 9, …`). Conjecture: it is a permutation of the natural
numbers.

Conventions:
* The sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is ignored); `k ≥ 1` and `j ≥ 1`.
* Three numbers `x, y, z` "form an arithmetic progression in any order" when one of them is the
  average of the other two: `2x = y + z ∨ 2y = x + z ∨ 2z = x + y`.
* "As small as possible" is the greedy rule: `a(1) = 1` and `a(n)` is the least positive
  integer, different from all earlier terms, such that no triple `a(n-2k), a(n-k), a(n)` with
  `k ≥ 1` and `n - 2k ≥ 1` is an arithmetic progression in any order. (Every triple of
  equally spaced positions is checked when its last term is chosen.) Such a value always exists,
  since only finitely many values are excluded, so `a` is uniquely determined.
* "Permutation of the natural numbers": `a` is injective on `n ≥ 1` and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a262942

/-- `x, y, z` form a 3-term arithmetic progression in some order. -/
def IsAP3 (x y z : ℕ) : Prop :=
  2 * x = y + z ∨ 2 * y = x + z ∨ 2 * z = x + y

/-- `a` satisfies the greedy rule of A262942 (offset 1). -/
def IsA262942 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsLeast {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n → a j ≠ m) ∧
          ∀ k : ℕ, 1 ≤ k → 2 * k < n → ¬ IsAP3 (a (n - 2 * k)) (a (n - k)) m} (a n)

/-- A262942 is a permutation of the positive integers. -/
theorem main : ∀ a : ℕ → ℕ, IsA262942 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a262942
