import Mathlib

/-!
# Factors of p^c + 1 congruent to -1 modulo p^a

Source: https://mathoverflow.net/questions/248276

Credit: Sudharsan Rajendiran

The third line of inquiry in the question asks: given a > 1 and c > 2a, are there only finitely
many primes p such that p^c + 1 has a factor congruent to -1 modulo p^a? An answer gives a
heuristic suggesting that there are only finitely many such primes when a > 1; we state that
direction.

Conventions: a factor is a positive divisor d of p^c + 1, and d is congruent to -1 modulo p^a
means d % p^a = p^a - 1. The question works with odd primes p; including p = 2 changes the set
by at most one element, so finiteness is unaffected.
-/

namespace OMA.S_mo_248276

/-- The primes p such that p^c + 1 has a positive divisor congruent to -1 modulo p^a. -/
def badPrimes (a c : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ d : ℕ, d ∣ p ^ c + 1 ∧ d % p ^ a = p ^ a - 1}

theorem main : ∀ a c : ℕ, 1 < a → 2 * a < c → (badPrimes a c).Finite := by
  sorry

end OMA.S_mo_248276
