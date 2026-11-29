import Mathlib

/-!
# A195307: record positions of the number of oblong divisors

Source: https://oeis.org/A195307
Credit: @gaudinfrederic

Definition (OEIS): where records occur in `A129308` (and `A195155`) -
equivalently, the integers whose number of oblong divisors sets a new
record; an oblong number is a product `m * (m + 1)`.

Conjecture (verbatim in the entry, David A. Corneth 2021): "for each
term `k > 1` in the sequence there exists prime `p` such that `k / p`
is in the sequence." `main` states that claim on the set of record
positions.

## Encoding

* `oblong n`: the divisors of `n` of the form `m * (m + 1)`; it is a
  subset of `n.divisors`, hence finite for `n ≥ 1`, so `ncard` is the
  divisor count `A129308 n`.
* `isRec k`: `k` sets a new record of the oblong-divisor count among
  positive integers (`j` ranges over `j ≥ 1` so that `k = 1` is the
  first record, matching `a(1) = 1`; `k = 0` is excluded since every
  oblong number divides `0`).
* `main`: every record `k > 1` is a prime multiple of a smaller
  record - the verbatim conjecture.
-/

namespace OMA.S_oeis_a195307

/-- The oblong divisors of `n`: divisors of the form `m * (m + 1)`. -/
def oblong (n : ℕ) : Set ℕ :=
  {d | d ∣ n ∧ ∃ m : ℕ, d = m * (m + 1)}

/-- `A129308 n`: the number of oblong divisors of `n`. -/
noncomputable def oblCnt (n : ℕ) : ℕ := (oblong n).ncard

/-- `k` is a record position of the oblong-divisor count: no smaller
positive integer has as many oblong divisors. -/
def isRec (k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < k → oblCnt j < oblCnt k

/-- Corneth's conjecture in A195307: every record `k > 1` is a prime
multiple `p * (k / p)` of another record `k / p`. -/
theorem main :
    ∀ k : ℕ, isRec k → 1 < k →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ k ∧ isRec (k / p) := by
  sorry

end OMA.S_oeis_a195307
