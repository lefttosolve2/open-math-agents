import Mathlib

/-!
# Gilbreath's conjecture (OEIS A366032)

Source: https://oeis.org/A366032
Credit: @crapimge

A366032 is described as the difference d between the least odd integer that would disprove Gilbreath's
conjecture and prime(n). Its comments spell out the construction: the leading row of the table lists
the primes, and each next row is formed by taking the absolute differences of consecutive entries of
the previous row; Gilbreath's conjecture is the assertion that the first entry of every row after the
leading one is 1. The entry records that k = 7 is the least odd integer that disproves the conjecture
when it replaces prime(3) = 5, which is why a(3) = 7 - 5 = 2, and similarly that k = 23 does so for
prime(6) = 13.

The open, truth-valued content of that entry is Gilbreath's conjecture itself, which is what is stated
here: in the table of iterated absolute differences of the primes, every row from the first difference
row on starts with 1.

Conventions:
* The primes are indexed from zero, so iterDiff 0 k = Nat.nth Nat.Prime k is the (k+1)-st prime
  (iterDiff 0 0 = 2); this is the leading row of the table. The definition is noncomputable only
  because Nat.nth is (it selects the k-th prime by classical search), not because of any axiom.
* Each following row consists of absolute differences of consecutive entries of the previous row,
  computed in the integers so that no truncated subtraction occurs, and the entries stay natural
  numbers through Int.natAbs.
* The row index i = 0 is excluded in the conclusion because the leading row starts with the prime 2,
  not with 1; the conjecture is about the rows obtained after at least one difference step. This
  matches the source, whose check is that the n-th iterated difference of the row (prime 1, ..., prime
  n, k) is the single entry 1.
* Checked numerically: the first 20 difference rows of the primes all start with 1.
-/

namespace OMA.S_oeis_a366032

/-- The k-th entry of the i-th row of the table of iterated absolute differences of the primes. -/
noncomputable def iterDiff : ℕ → ℕ → ℕ
  | 0, k => Nat.nth Nat.Prime k
  | i + 1, k => ((iterDiff i (k + 1) : ℤ) - (iterDiff i k : ℤ)).natAbs

/-- Gilbreath's conjecture: every row of the absolute difference table of the primes, from the first
difference row on, starts with 1. -/
theorem main : ∀ i : ℕ, 0 < i → iterDiff i 0 = 1 := by
  sorry

end OMA.S_oeis_a366032
