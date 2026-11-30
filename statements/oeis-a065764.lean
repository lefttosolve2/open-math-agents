import Mathlib

/-!
# A065764: Sum of divisors of square numbers.

Source: https://oeis.org/A065764
Credit: @haibaoseal

`a n = sigma (n ^ 2)` (offset `1`, so `a 1 = sigma 1 = 1`).

The entry (comment by Bernard Schott, Jan 17 2021) records two claims about the prime values
of this sequence, which are exactly what `main` states:

1. The subsequence of primes is `A023195 \ {3}`: a prime `p` occurs among the `a n` if and only
   if `p` is the sum of the divisors of some positive integer (`A023195`) and `p != 3`.  The
   exclusion of `3` is the only obstruction: `3 = sigma 2` arises with exponent `q = 2` in
   `sigma (p ^ (q - 1)) = Phi_q (p)`, while prime values of `a n = sigma (n ^ 2)` correspond to
   odd cyclotomic indices `q = 2s + 1`.
2. `31` is the only prime that occurs twice in the data, because `31 = sigma 16 = sigma 25`
   (i.e. `31 = Phi_5 (2) = Phi_3 (5)`, the known solution of the Goormaghtigh equation; see the
   Wikipedia link on the entry).  This is the open part, stated here as the conjecture the
   comment expresses: two equal prime values of `a` come from the same square, or from the pair
   `16, 25`.

Reading decision: the comment says the 31-claim empirically (`only known prime to be twice in
the data`); it is formalized as the conjecture it asserts, with the pair `{16, 25}` included so
that the statement matches the data.  `sigma` is written out as the divisor sum.
-/

namespace OMA.S_oeis_a065764

/-- `sigma n`, the sum of the positive divisors of `n` (OEIS A000203). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- OEIS A065764: the sum of the divisors of the square `n ^ 2`. -/
def a (n : ℕ) : ℕ := sigma (n ^ 2)

/-- The two claims recorded in the entry on the prime values of `a`. -/
theorem main :
    (∀ p : ℕ, Nat.Prime p →
        ((∃ n : ℕ, a n = p) ↔ (∃ m : ℕ, sigma m = p) ∧ p ≠ 3)) ∧
    (a 4 = 31 ∧ a 5 = 31 ∧ ∀ n m : ℕ, a n = a m → Nat.Prime (a n) →
        n ^ 2 = m ^ 2 ∨ (n ^ 2 = 16 ∧ m ^ 2 = 25) ∨ (n ^ 2 = 25 ∧ m ^ 2 = 16)) := by
  sorry

end OMA.S_oeis_a065764
