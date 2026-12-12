import Mathlib

/-!
# (1 + 1/(k(k + 1)))ᵏ ≥ 1 + 1/(k + 1)

The question asks whether `(1 + 1/(k(k + 1)))ᵏ ≥ 1 + 1/(k + 1)` holds for all `k ∈ ℕ`, and how to prove it.
Formalized here for natural `k ≥ 1` (for `k = 0` the left side is `1` and the right side is `2`).

Source: https://math.stackexchange.com/questions/486632
-/

namespace OMA.S_mse_486632

theorem main : ∀ k : ℕ, 1 ≤ k → (1 + 1 / ((k : ℝ) * (k + 1))) ^ k ≥ 1 + 1 / ((k : ℝ) + 1) := by
  sorry

end OMA.S_mse_486632
