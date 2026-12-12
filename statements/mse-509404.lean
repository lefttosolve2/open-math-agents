import Mathlib

/-!
# (n+1)(n+2)⋯(2n) = 2^n · 1 · 3 · 5 ⋯ (2n−1)

The question asks to prove `(n+1)(n+2)⋯(2n) = 2^n · 1 · 3 · 5 ⋯ (2n−1)` for all positive integers `n`.
Formalized here for every natural `n`, as `∏_{i<n} (n+i+1) = 2^n ∏_{i<n} (2i+1)`.

Source: https://math.stackexchange.com/questions/509404
-/

namespace OMA.S_mse_509404

theorem main : ∀ n : ℕ, ∏ i ∈ Finset.range n, (n + i + 1) = 2 ^ n * ∏ i ∈ Finset.range n, (2 * i + 1) := by
  sorry

end OMA.S_mse_509404
