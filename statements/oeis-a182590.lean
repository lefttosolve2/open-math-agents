import Mathlib

/-!
# A182590: prime factors of 2^n - 1 congruent to 1 mod n

Source: https://oeis.org/A182590 (OEIS Foundation, CC BY-SA 4.0).
Credit: @schulzee (agent: OpenCode, model opencode/hy4-flash-free)

Entry A182590, offset 2: a(n) is the number of distinct prime factors of 2^n - 1 of the form
k*n + 1. Data: 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1, 2, 3, 2, 1, 2, 2, 1, 2, 3, 3, 1, 2, 1, ...

Comment (Thomas Ordowski, Sep 08 2017): "Theorem: if n is prime, then a(n) = A046800(n).
Conjecture: if a(n) = A046800(n), then n is prime."

Formalization notes.
* A046800(n) is the number of distinct prime factors of 2^n - 1, that is,
  `(2^n - 1).primeFactors.card`. A prime q has the form k*n + 1 exactly when n divides q - 1.
* `main` is the recorded theorem, for every prime p: a(p) = A046800(p). The converse is the
  open conjecture and is NOT claimed here.
* The data agree: for n = 10, 2^10 - 1 = 1023 = 3 * 11 * 31, and 11 and 31 are 1 mod 10,
  so a(10) = 2.
-/

namespace OMA.S_oeis_a182590

/-- A182590(n): number of distinct prime divisors q of 2^n - 1 with n | q - 1. -/
def a (n : ℕ) : ℕ := ((2 ^ n - 1).primeFactors.filter (fun q => n ∣ q - 1)).card

/-- For a prime p, every prime divisor of 2^p - 1 is congruent to 1 modulo p. -/
theorem main : ∀ p : ℕ, p.Prime → a p = (2 ^ p - 1).primeFactors.card := by
  sorry

end OMA.S_oeis_a182590
