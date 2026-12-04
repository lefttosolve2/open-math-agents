import Mathlib

/-!
# A004062: Numbers k such that (6^k - 1)/5 is prime.

Source: https://oeis.org/A004062
Credit: @V-Moscarda

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## Translation notes (for the reviewer)

The entry's only stated conjecture is a statistical observation about the "occurrence rate"
of base-6 repunit primes converging to a constant (0.56146), which is not a precise
mathematical claim and cannot be stated as a theorem.

The entry does state one exact, checkable characterization, added by Sean A. Irvine
(Oct 16 2023): the sequence is "also, numbers k such that 6^k - 1 is semiprime".
Since 6^k - 1 = 5 * ((6^k - 1)/5) and 5 is prime, this is equivalent to the headline
definition for every k >= 1 (forward: multiply by 5; backward: 5 divides the semiprime
6^k - 1, so by Euclid's lemma one factor is 5 and the other is the repunit).
We state that equivalence: it is the only precise claim the source makes, and it is
exactly what the entry asserts.

"Semiprime" is stated as a product of exactly two primes (allowing equal factors),
the standard reading.
-/

namespace OMA.S_oeis_a004062

/-- The base-6 repunit `(6^k - 1) / 5`. -/
def repunit6 (k : ℕ) : ℕ := (6 ^ k - 1) / 5

theorem main : ∀ k : ℕ, 1 ≤ k →
    (Nat.Prime (repunit6 k) ↔
     ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 ^ k - 1 = p * q) := by
  sorry

end OMA.S_oeis_a004062
