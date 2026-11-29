import Mathlib

/-!
# OEIS A330154

[Source](https://oeis.org/A330154)

At the one-based index `i`, a prime value `d` points to `i - d`; any other value points
to `i + d`. The entry's construction scans the indices in increasing order and takes the
least positive value that has not been used, points beyond index 1, and points to an index
with no predecessor among the already assigned indices. The conjecture is that every
positive value occurs in this greedy sequence.
-/

namespace OMA.S_oeis_a330154

/-- The successor index associated with value `d` at index `i`. -/
def successor (i d : ℕ) : ℤ :=
  if d.Prime then (i : ℤ) - d else (i : ℤ) + d

/-- The local selection rule at a one-based index. -/
def Eligible (a : ℕ → ℕ) (i d : ℕ) : Prop :=
  0 < d ∧ 1 < successor i d ∧
    ∀ j : ℕ, 0 < j → j < i →
      a j ≠ d ∧ successor j (a j) ≠ successor i d

/-- The greedy sequence exists and is a permutation of the positive integers. -/
theorem main :
    ∃ a : ℕ → ℕ,
      (∀ i : ℕ, 0 < i → IsLeast {d : ℕ | Eligible a i d} (a i)) ∧
      (∀ d : ℕ, 0 < d → ∃ i : ℕ, 0 < i ∧ a i = d) := by
  sorry

end OMA.S_oeis_a330154
