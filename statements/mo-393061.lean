import Mathlib

/-!
# Dirichlet's theorem on primes in arithmetic progressions

The question proposes an alternate proof of Dirichlet's theorem, which it states: for natural numbers
`m, a` that are relatively prime, there are infinitely many primes `q ≡ a (mod m)`. Formalized here:
that theorem, exactly as the question states it (with `m > 0`).

Source: https://mathoverflow.net/questions/393061
-/

namespace OMA.S_mo_393061

theorem main : ∀ m a : ℕ, 0 < m → Nat.Coprime a m → {q : ℕ | q.Prime ∧ q ≡ a [MOD m]}.Infinite := by
  sorry

end OMA.S_mo_393061
