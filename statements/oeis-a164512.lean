import Mathlib

/-!
# A164512: Prime power pairs of form (p^a, q^b = p^a + 1), a >= 1, b >= 1.

Source: https://oeis.org/A164512
Credit: @moopmopper

Comment in the entry: It is conjectured that there exist an infinite number of Mersenne primes.

Conventions:
* A Mersenne prime is a prime of the form 2^n - 1 (Mathlib `mersenne n = 2 ^ n - 1`); these are
  the odd members of the pairs (2^n - 1, 2^n) occurring in this sequence.
* There exist an infinite number of Mersenne primes is encoded as: the set of natural numbers
  that are prime and equal to `mersenne n` for some n is infinite.
* The entry also remarks that it is not known whether the sequence itself is infinite (but it
  is believed to be). This file states only the explicitly conjectured claim above, the one
  chosen as this problem's statement; it implies that the sequence is infinite.
-/

namespace OMA.S_oeis_a164512

theorem main : Set.Infinite {q : ℕ | q.Prime ∧ ∃ n : ℕ, q = mersenne n} := by
  sorry

end OMA.S_oeis_a164512
