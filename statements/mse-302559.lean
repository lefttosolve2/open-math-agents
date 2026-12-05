import Mathlib

/-!
# If p is the least prime factor of composite n and p^3 > n, then n/p is prime

The question asks: if `n` is composite, `p` is its least prime factor and `p > ∛n`, show that `n/p` is prime. Formalized with `p = n.minFac`, composite as `1 < n` and not prime, and `p > ∛n` as `n < p^3`.

Source: https://math.stackexchange.com/questions/302559
-/

namespace OMA.S_mse_302559

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → n < n.minFac ^ 3 → (n / n.minFac).Prime := by
  sorry

end OMA.S_mse_302559
