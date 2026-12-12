import Mathlib

/-!
# A081053: sum of a prime and the square of a prime

Source: https://oeis.org/A081053 , https://arxiv.org/abs/0801.0130
Credit: @markbentzjr

The OEIS entry consists of the integers representable as `p ^ 2 + q` with `p` and `q` prime.
Its only comment is the phrase "Suggested by a Goldbach-type conjecture"; that phrase does not
itself supply quantifiers. The standard Goldbach-type conjecture for exactly this representation
is explicit in Kumchev and Liu, *Sums of primes and squares of primes in short intervals*:
writing `H₂` for the set of even integers not congruent to `1` modulo `3`, every sufficiently
large member of `H₂` is a sum of a prime and the square of a prime.

Conventions:
- `IsPrimePlusPrimeSquare n` uses `p` for the squared prime and `q` for the additive prime. The
  two primes are not required to be distinct: neither the OEIS formula nor the standard
  representation imposes distinctness.
- "Sufficiently large" is encoded in the standard way as `∃ N, ∀ n ≥ N`. No explicit threshold
  is supplied by the source.
- The admissible congruence classes are written exactly as the separate conditions `n % 2 = 0`
  and `n % 3 ≠ 1`, rather than combining them modulo `6`.
- Odd integers are outside the eventual conjecture: in an odd representation one of the two
  primes must be `2`, so those representations form only sparse exceptional families. They are
  still part of the OEIS sequence when they occur.
- The theorem is quantified over natural numbers. Since it is eventual, adding a separate
  positivity hypothesis would not change its content.
- A finite Python enumeration of `IsPrimePlusPrimeSquare` reproduces the OEIS data exactly
  through `108` (all 68 displayed terms and no others up to that bound).
-/

namespace OMA.S_oeis_a081053

/-- `n` is a sum of the square of a prime `p` and a prime `q`. -/
def IsPrimePlusPrimeSquare (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p ^ 2 + q

/-- The Goldbach-type conjecture for sums of a prime and the square of a prime. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 0 → n % 3 ≠ 1 →
    IsPrimePlusPrimeSquare n := by
  sorry

end OMA.S_oeis_a081053
