import Mathlib

/-!
# n! ≥ 2ⁿ⁻¹ for n ≥ 1

The question: prove `n! ≥ 2ⁿ⁻¹` for all `n ∈ ℕ` by induction; the asker is stuck on the step. Stated for `n ≥ 1`. From `2^{m−1} ≤ m!`, `2ᵐ = 2·2^{m−1} ≤ 2·m! ≤ (m + 1)·m! = (m + 1)!`.

Source: https://math.stackexchange.com/questions/2705478
-/

namespace OMA.S_mse_2705478

theorem main : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ Nat.factorial n := by
  sorry

end OMA.S_mse_2705478
