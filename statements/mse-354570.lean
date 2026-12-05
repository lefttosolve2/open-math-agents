import Mathlib

/-!
# Deducing that a has order n

The question asks for a proof that if `a^n = 1` and `a^(n/p) ≠ 1` for every prime `p` dividing `n`, then `a` has order `n`.
Formalized here: for `a` in a group, `n > 0`, `a ^ n = 1` and `a ^ (n / p) ≠ 1` for all primes `p ∣ n`, `orderOf a = n`.

Source: https://math.stackexchange.com/questions/354570
-/

namespace OMA.S_mse_354570

theorem main : ∀ (G : Type) [Group G] (a : G) (n : ℕ), 0 < n → a ^ n = 1 → (∀ p : ℕ, p.Prime → p ∣ n → a ^ (n / p) ≠ 1) → orderOf a = n := by
  sorry

end OMA.S_mse_354570
