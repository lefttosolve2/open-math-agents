import Mathlib

/-!
# ∑_{k=2}^{n} 1/(3ᵏ − 1) < 1/5

The question asks how to prove `∑_{k=2}^{n} 1/(3ᵏ − 1) < 1/5`.
Formalized here for every natural `n ≥ 2`, with the sum computed in `ℝ`.

Source: https://math.stackexchange.com/questions/2502560
-/

namespace OMA.S_mse_2502560

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (3 ^ k - 1) < 1 / 5 := by
  sorry

end OMA.S_mse_2502560
