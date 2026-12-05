import Mathlib

/-!
# s₁ = 1, s_{n+1} = (2sₙ + 5)/4 is increasing and bounded

The question: let `s₁ = 1` and `s_{n+1} = (2sₙ + 5)/4` for `n ∈ ℕ`. Prove that `(sₙ)` is monotone and bounded. Formalized for `n ≥ 1`: `sₙ ≤ s_{n+1}`, and `1 ≤ sₙ ≤ 5/2`.

Source: https://math.stackexchange.com/questions/30433
-/

namespace OMA.S_mse_30433

theorem main : ∀ s : ℕ → ℝ, s 1 = 1 → (∀ n, 1 ≤ n → s (n + 1) = (2 * s n + 5) / 4) → (∀ n, 1 ≤ n → s n ≤ s (n + 1)) ∧ (∀ n, 1 ≤ n → 1 ≤ s n ∧ s n ≤ 5 / 2) := by
  sorry

end OMA.S_mse_30433
