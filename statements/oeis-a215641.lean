import Mathlib

/-!
# Prime concatenations with one prime of each length

Source: https://oeis.org/A215641
Credit: @stoyanov-x

For each `n`, OEIS A215641 gives the smallest prime obtained by concatenating
a one-digit prime, a two-digit prime, and so on through an `n`-digit prime.
The source conjectures that such a prime always exists.

The statement below uses existence rather than a recursive minimum. This is
equivalent to the source conjecture while avoiding any appeal to an
unconstructed choice function.
-/

namespace OMA.S_oeis_a215641

/-- Decimal concatenation of two natural numbers. -/
def concat (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 b) ++ Nat.digits 10 a)

/-- Concatenate a finite family in increasing index order. -/
def concatFamily {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => concat acc (p i)) 0

/-- `p` has exactly `d` decimal digits. -/
def hasDecimalLength (p d : ℕ) : Prop :=
  10 ^ (d - 1) ≤ p ∧ p < 10 ^ d

/-- **OEIS A215641 conjecture.** For every positive `n`, there is a prime
formed by concatenating primes of lengths `1, 2, ..., n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p : Fin n → ℕ,
        (∀ i : Fin n, (p i).Prime ∧ hasDecimalLength (p i) (i + 1)) ∧
          (concatFamily p).Prime := by
  sorry

end OMA.S_oeis_a215641
