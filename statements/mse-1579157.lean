import Mathlib

/-!
# If gcd(a, pq) = 1 then a^{lcm(p − 1, q − 1)} ≡ 1 (mod pq)

The question asks: given odd primes `p`, `q`, prove that if `gcd(a, pq) = 1` then `a^{lcm(p − 1, q − 1)} ≡ 1 (mod pq)`.
Formalized here for natural `a` and primes `p ≠ q`; the hypothesis `p ≠ q` is added because for `p = q` the claim would say `a^{p−1} ≡ 1 (mod p²)`, which fails (e.g. `p = 3`, `a = 2`). Oddness is not needed.

Source: https://math.stackexchange.com/questions/1579157
-/

namespace OMA.S_mse_1579157

theorem main : ∀ p q a : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime a (p * q) → a ^ Nat.lcm (p - 1) (q - 1) ≡ 1 [MOD p * q] := by
  sorry

end OMA.S_mse_1579157
