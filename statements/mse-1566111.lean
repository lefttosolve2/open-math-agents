import Mathlib

/-!
# (n) is a prime ideal of ℤ iff n is prime or zero

The question: prove that the ideal `(n)` of `ℤ` is prime if and only if `n` is a prime or `n = 0`. Stated for `n ∈ ℕ` (the ideals `(n)` and `(−n)` agree). `(0)` is prime because `ℤ` is a domain; for `n ≠ 0`, `(n)` is prime iff `n` is a prime element of `ℤ`, iff `n` is a prime number.

Source: https://math.stackexchange.com/questions/1566111
-/

namespace OMA.S_mse_1566111

theorem main : ∀ n : ℕ, (Ideal.span {(n : ℤ)}).IsPrime ↔ n = 0 ∨ n.Prime := by
  sorry

end OMA.S_mse_1566111
