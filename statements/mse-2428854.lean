import Mathlib

/-!
# sum_{i=1}^n i(n - i) = C(n+1, 3)

The question asks to prove `∑_{i=1}^n i·(n - i) = C(n+1, 3)`.
Formalized here for every natural `n` (the subtraction never truncates since `i ≤ n`).

Source: https://math.stackexchange.com/questions/2428854
-/

namespace OMA.S_mse_2428854

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * (n - i) = (n + 1).choose 3 := by
  sorry

end OMA.S_mse_2428854
