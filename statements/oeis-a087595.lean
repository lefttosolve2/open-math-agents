import Mathlib

/-!
# One prime of every decimal length with prime digit differences

Source: https://oeis.org/A087595
Credit: @stoyanov-x

For a decimal numeral, concatenate the absolute differences of each pair of
successive digits from left to right. OEIS A087593 consists of primes whose
digit-difference number is prime. OEIS A087595 records the smallest such prime
of each decimal length and conjectures that this sequence is infinite.

Equivalently, every decimal length from two onward contains at least one such
prime. That formulation is stated below.
-/

namespace OMA.S_oeis_a087595

/-- The decimal digits of `n`, from most significant to least significant. -/
def decimalDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- Absolute difference between two natural numbers. -/
def digitDistance (a b : ℕ) : ℕ :=
  Int.natAbs ((a : ℤ) - (b : ℤ))

/-- The natural number obtained by concatenating the absolute differences of
successive decimal digits, from left to right. A one-digit input produces zero. -/
def digitDifferenceNumber (n : ℕ) : ℕ :=
  let ds := decimalDigits n
  (ds.zipWith digitDistance ds.tail).foldl (fun acc d => acc * 10 + d) 0

/-- `n` is a prime whose digit-difference number is also prime. -/
def isTerm (n : ℕ) : Prop :=
  n.Prime ∧ (digitDifferenceNumber n).Prime

/-- `p` has exactly `d` decimal digits. -/
def hasDecimalLength (p d : ℕ) : Prop :=
  10 ^ (d - 1) ≤ p ∧ p < 10 ^ d

/-- **OEIS A087595 conjecture.** For every decimal length at least two, there
is a prime of that length whose digit-difference number is prime. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∃ p : ℕ, hasDecimalLength p d ∧ isTerm p := by
  sorry

end OMA.S_oeis_a087595
