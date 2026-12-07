import Mathlib

/-!
# Iterating x ↦ ⌊3x/2⌋ from an odd x ≥ 3 reaches an even number

The question: for an odd natural `x`, the sequence `a₀ = x`, `aₙ = ⌊3aₙ₋₁/2⌋` eventually contains an even number. For `x = 1` the sequence is constantly `1`, so the statement takes `x ≥ 3`. On naturals `⌊3a/2⌋` is `3a/2` with floor division. If every term were odd, `aₙ₊₁ − 1 = (3/2)(aₙ − 1)`, so `2ⁿ(aₙ − 1) = 3ⁿ(x − 1)` and `2ⁿ ∣ x − 1` for all `n`, impossible for `x − 1 > 0`.

Source: https://math.stackexchange.com/questions/2354152
-/

namespace OMA.S_mse_2354152

theorem main : ∀ x : ℕ, Odd x → 3 ≤ x → ∀ a : ℕ → ℕ, a 0 = x → (∀ n, a (n + 1) = 3 * a n / 2) → ∃ n, Even (a n) := by
  sorry

end OMA.S_mse_2354152
