import Mathlib

/-!
# A259672: consecutive pairs of terms

Source: https://oeis.org/A259672
Credit: @reiavalon

A259672 lists the natural numbers `k` for which the greatest prime divisor of
`k + 1` is the smallest prime larger than the greatest prime divisor of `k`.
The entry then lists the pairs of consecutive numbers that both belong to the
sequence:

  (8, 9), (20, 21), (114, 115), (169, 170), (2664, 2665), ...

and states: "Conjecturally, this subsequence is probably infinite."  The
immediately preceding subject is the subsequence of pairs, so the conjecture
is read here as: infinitely many `k` have both `k` and `k + 1` in A259672.
This is the reading in the author's original revision of the entry, where the
list of pairs and the conjecture sentence were added together.

The theorem body stays `sorry`: this file only states the conjecture.
-/

namespace OMA.S_oeis_a259672

/-- The greatest prime divisor of `n`, with value `0` for `n = 0` and `n = 1`
(whose finsets of prime divisors are empty). -/
def greatestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The least prime strictly greater than `p`.  The set is nonempty by
Euclid's theorem, so `sInf` is the intended prime. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- `k` belongs to A259672: `k ≥ 2` and the greatest prime divisor of `k + 1`
is the least prime greater than the greatest prime divisor of `k`. -/
def inSequence (k : ℕ) : Prop :=
  2 ≤ k ∧ greatestPrimeFactor (k + 1) = nextPrime (greatestPrimeFactor k)

/-- Infinitely many integers `k` start a pair of consecutive terms of A259672. -/
theorem main : {k : ℕ | inSequence k ∧ inSequence (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a259672
