import Mathlib

/-!
# Any n+1 numbers from {1, ..., 2n} include two that sum to 2n+1

The question asks: for `n ≥ 1` and an `(n+1)`-subset `S` of `{1, ..., 2n}`, prove that two numbers in `S` sum to `2n+1`.
Formalized here for a finite set of naturals inside `[1, 2n]` with `n + 1` elements.

Source: https://math.stackexchange.com/questions/314629
-/

namespace OMA.S_mse_314629

theorem main : ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 * n) → S.card = n + 1 → ∃ a ∈ S, ∃ b ∈ S, a + b = 2 * n + 1 := by
  sorry

end OMA.S_mse_314629
