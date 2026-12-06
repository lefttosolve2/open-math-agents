import Mathlib

/-!
# A182590: Number of distinct prime factors of 2^n - 1 of the form k*n + 1.

Source: https://oeis.org/A182590
Credit: @moopmopper

Comment in the entry (Thomas Ordowski, Sep 08 2017): Theorem: if n is prime, then
a(n) = A046800(n). Conjecture: if a(n) = A046800(n), then n is prime. Problem: is
a(n) < A046800(n) for every composite n?

Conventions:
* Offset 2: the claim is for every n >= 2.
* a(n) is the number of distinct primes p dividing 2^n - 1 with p = k*n + 1 for some k, i.e.
  p mod n = 1 (for n >= 2; k = 0 would give p = 1, not a prime). A046800(n) is the number of
  distinct prime factors of 2^n - 1 (`(2 ^ n - 1).primeFactors.card`).
* The conjecture is stated as: for n >= 2, a(n) = A046800(n) implies n prime. Since always
  a(n) <= A046800(n), this is the same as the Problem's affirmative answer
  (a(n) < A046800(n) for every composite n).
-/

namespace OMA.S_oeis_a182590

/-- A182590: the number of distinct prime factors `p` of `2 ^ n - 1` with `p % n = 1`. -/
def a (n : ℕ) : ℕ := ((2 ^ n - 1).primeFactors.filter (fun p => p % n = 1)).card

theorem main : ∀ n : ℕ, 2 ≤ n → a n = (2 ^ n - 1).primeFactors.card → n.Prime := by
  sorry

end OMA.S_oeis_a182590
