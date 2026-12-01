import Mathlib

/-!
# The Collatz conjecture

Source: https://en.wikipedia.org/wiki/Collatz_conjecture · proposed by L. Collatz (1937); discussed
on MathOverflow (mo-456471).

Conjecture: iterating the map `n ↦ n/2` for even `n` and `n ↦ 3n+1` for odd `n` reaches `1` from
every positive starting value.

Credit: @jazspid
-/

namespace OMA.S_mo_456471

/-- The Collatz map: halve even numbers, send odd numbers to `3n + 1`. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture: every positive integer eventually reaches `1`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 := by
  sorry

end OMA.S_mo_456471
