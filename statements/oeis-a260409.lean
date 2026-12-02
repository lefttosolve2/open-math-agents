import Mathlib

/-!
# A260409: Bisection of A260310.

Source: https://oeis.org/A260409
Credit: @radiatus-generis

A260310 lists pairs (j, k), 2 ≤ j < k, ordered by the larger member k (then by j), such that
A008472(j) + A008472(k) = A069359(j) + A069359(k) and A008472(k) ≠ A069359(k)
(this is the condition of Robert G. Wilson v's Mathematica program in A260310; it reproduces the
listed data 3,8, 7,16, 11,18, 7,27, ...). Here A008472(n) is the sum of the distinct primes
dividing n and A069359(n) = n * Σ_{p | n} 1/p = Σ_{p | n} n/p.

A260408(n) = A260310(2n-1) is the lesser member and A260409(n) = A260310(2n) the greater member
of the n-th pair. Every pair occurs once, so the conjecture "when A260409(n) is composite,
A260408(n) is prime, and vice versa" is stated for every pair in the set.
Both members are ≥ 2, so "composite" means "not prime".
-/

namespace OMA.S_oeis_a260409

/-- A008472: sum of the distinct primes dividing `n`. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- A069359: `n * Σ_{p | n} 1/p`, computed as `Σ_{p | n} n / p` (each `p` divides `n`). -/
def invSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- `(j, k)` is a pair of A260310 (`j` lesser, `k` greater member). -/
def IsPair (j k : ℕ) : Prop :=
  2 ≤ j ∧ j < k ∧ sopf j + sopf k = invSum j + invSum k ∧ sopf k ≠ invSum k

theorem main : ∀ j k : ℕ, IsPair j k → (Nat.Prime j ↔ ¬ Nat.Prime k) := by
  sorry

end OMA.S_oeis_a260409
