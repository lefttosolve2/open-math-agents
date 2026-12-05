import Mathlib

/-!
# If gcd(a, b) > 1 there is at most one prime of the form an + b

The question asks: let `a, b ∈ ℤ`; show that if `gcd(a, b) > 1`, then there can be at most one prime of the form `p = an + b`. Primes are the positive primes `p : ℕ`, and `n` ranges over `ℤ`.

Source: https://math.stackexchange.com/questions/2694108
-/

namespace OMA.S_mse_2694108

theorem main : ∀ a b : ℤ, 1 < Int.gcd a b → ∀ p q : ℕ, p.Prime → q.Prime → (∃ n : ℤ, (p : ℤ) = a * n + b) → (∃ n : ℤ, (q : ℤ) = a * n + b) → p = q := by
  sorry

end OMA.S_mse_2694108
