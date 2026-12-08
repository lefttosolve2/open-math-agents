import Mathlib

/-!
# A387201: Numbers k such that 32 * 3^k + 1 is prime.

Source: https://oeis.org/A387201
Credit: @moopmopper

Comment in the entry: Conjecture: This sequence intersects with A387197 at k = 4 to form twin
primes with center N = 2^5 * 3^4 = 2592 = A027856(10). Any such intersection has to be at an
even k because if k is odd, either N-1 or N+1 has to be divisible by 5. [...]

Conventions:
* A387197 is the sequence of numbers k such that 32 * 3^k - 1 is prime (as defined in that
  entry; its first terms are 0, 3, 4, 6, 46). So k lies in both sequences exactly when
  32 * 3^k - 1 and 32 * 3^k + 1 are both prime, i.e. they are twin primes with center
  N = 2^5 * 3^k = 32 * 3^k.
* The conjecture that the two sequences intersect at k = 4 is read as saying that k = 4 is
  their only common element (this is how the rest of the comment treats it: a covering argument
  rules out all k except k == 4 (mod 60), and a search is reported to make another common
  element in that class very unlikely). That k = 4 is common (2591 and 2593 are prime) is part
  of the statement.
* k ranges over all natural numbers, k = 0 included, as both entries start at k = 0
  (32 * 3^0 - 1 = 31 is prime, 32 * 3^0 + 1 = 33 is not).
* The subtraction 32 * 3^k - 1 is natural-number subtraction; it is exact since 32 * 3^k >= 32.
-/

namespace OMA.S_oeis_a387201

theorem main : ∀ k : ℕ, ((32 * 3 ^ k - 1).Prime ∧ (32 * 3 ^ k + 1).Prime) ↔ k = 4 := by
  sorry

end OMA.S_oeis_a387201
