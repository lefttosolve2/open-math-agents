import Mathlib
/-
# A036462: ternary zero counts of powers of two

Source: https://oeis.org/A036462

A104320 records the number of digit `0`s in the base-3 expansion of
`2 ^ n`.  The sequence A036462 lists those counts that, conjecturally,
are never attained by any power of two; its second conjecture is that
this exceptional set is infinite.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that infinitude assertion.  Using the published table of
A104320 for `n <= 10000` (and independently recomputing the first `400`
terms) we found `56` unattained counts below the maximum observed value,
and they agree with the published prefix `115, 124, 139, 243, ...`.
The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a036462

/-- The number of digit `0`s in the ternary expansion of `2 ^ m`. -/
def ternaryZeroCount (m : ℕ) : ℕ := (Nat.digits 3 (2 ^ m)).count 0

theorem main :
    Set.Infinite {n : ℕ | ∀ m : ℕ, ternaryZeroCount m ≠ n} := by
  sorry

end OMA.S_oeis_a036462
