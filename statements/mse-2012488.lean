import Mathlib

/-!
# ∑_{k=2}^{n} 1/log_k(n!) = 1 for n ≥ 2

The question: prove `∑_{k=2}^{n} 1/log_k(n!) = 1` for all `n ≥ 2`. Since `1/log_k(n!) = log k / log(n!)`, the sum is `(log 2 + ⋯ + log n)/log(n!) = log(n!)/log(n!) = 1`; `log(n!) > 0` because `n! ≥ 2`.

Source: https://math.stackexchange.com/questions/2012488
-/

namespace OMA.S_mse_2012488

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, 1 / Real.logb k (Nat.factorial n) = 1 := by
  sorry

end OMA.S_mse_2012488
