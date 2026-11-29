import Mathlib

/-!
# A069883: smallest nontrivial palindromic n-th perfect power

Source: https://oeis.org/A069883
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the smallest nontrivial palindromic `n`-th
perfect power (`a(n) > 1` for `n > 1`).

Conjecture (verbatim in the entry): "sequence is bounded."

## Encoding

* `isPalPow m n`: `m > 1` is a palindrome in base `10` and a perfect
  `n`-th power (`m = k^n` for some `k`; `m > 1` forces `k ≥ 2`).
* `a(n)` is the least `m` with `isPalPow m n`; only four terms are
  listed in the source, so existence for every `n` is part of the
  conjectural content, and "the sequence is bounded" is stated in the
  strong witness form: some bound `C` admits a witness `m ≤ C` for
  every `n ≥ 2` (equivalent to `a(n) ≤ C` whenever `a(n)` exists).
  This avoids a least-element definition whose junk value on an empty
  set would trivialize boundedness.
-/

namespace OMA.S_oeis_a069883

/-- `m` is a nontrivial palindromic `n`-th perfect power. -/
def isPalPow (m n : ℕ) : Prop :=
  1 < m ∧ (Nat.digits 10 m).Palindrome ∧ ∃ k : ℕ, m = k ^ n

/-- The conjecture in A069883: the sequence of smallest palindromic
`n`-th powers is bounded. -/
theorem main : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, isPalPow m n ∧ m ≤ C := by
  sorry

end OMA.S_oeis_a069883
