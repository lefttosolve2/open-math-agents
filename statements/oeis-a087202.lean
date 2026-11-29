import Mathlib

/-!
# A087202: a(n) is the smallest m such that m > A037153(n) and n! + m is prime

Source: https://oeis.org/A087202
Credit: @trnorga

Formalizes the OEIS A087202 conjecture:

  Conjecture: For n > 1, a(n) is prime (compare the conjecture about A037153).
  Conjecture holds through 1200 terms.

Conventions:
* `firstM n` is A037153(n), the entry named a(n) = p - n!, where p is the smallest prime
  greater than n! + 1. Equivalently it is the least m > 1 such that n! + m is prime: for
  m > 1 the number n! + m can only be prime when m has no prime factor <= n, so the least
  candidate m is the least prime above n, and the two descriptions pick out the same
  integer (checked against the terms of A037153 and A087202, see below). `firstM` uses the
  least-m description with `Nat.find`; existence is proved from Euclid's theorem
  (`Nat.exists_infinite_primes`), so the definition is complete.
* `a n` is A087202(n): the least m with `firstM n < m` and `n! + m` prime. Per the OEIS
  comment this is the second such m, the first being A037153(n) = `firstM n`.
* `n !` is Mathlib's `Nat.factorial n`, and primality is `Nat.Prime`.
* The conjecture is stated for `n > 1`, exactly as in the entry. The first terms of A087202
  are 4, 5, 7, 7, 11, 13, 19, 31, ... (offset 1); note a(1) = 4 is not prime, which is why
  n = 1 is excluded.

Cross-checks against the entry data: `firstM` reproduces A037153 = 2, 3, 5, 5, 7, 7, 11,
23, 17, 11, 17, 29, ... for n = 1, 2, ..., and `a` reproduces A087202 = 4, 5, 7, 7, 11, 13,
19, 31, 23, 19, 19, 43, ... for n = 1, 2, ....
-/

namespace OMA.S_oeis_a087202

/-- A037153(n): the least `m > 1` such that `n! + m` is prime. -/
def firstM (n : ℕ) : ℕ :=
  Nat.find (show ∃ m : ℕ, 1 < m ∧ (n.factorial + m).Prime from by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n.factorial + 2)
    exact ⟨p - n.factorial, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩)

/-- A087202(n): the least `m` with `firstM n < m` such that `n! + m` is prime. -/
def a (n : ℕ) : ℕ :=
  Nat.find (show ∃ m : ℕ, firstM n < m ∧ (n.factorial + m).Prime from by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n.factorial + firstM n + 1)
    exact ⟨p - n.factorial, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩)

/-- For `n > 1`, the second `m` with `n! + m` prime is itself prime. -/
theorem main :
    ∀ n : ℕ, 1 < n → (a n).Prime := by
  sorry

end OMA.S_oeis_a087202
