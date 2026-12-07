import Mathlib

/-!
# The sequence x₁ = a^{1/k}, xₙ₊₁ = (a + xₙ)^{1/k} is bounded above

The question: let `k ∈ ℕ` with `k ≥ 2` and `a > 0`; let `x₁ = a^{1/k}` and `xₙ₊₁ = (a + xₙ)^{1/k}`; prove that the sequence is bounded above. The sequence is indexed from `0` and the `k`-th root is the real power `1/k`. By induction `0 ≤ xₙ ≤ a + 1`: if `0 ≤ t ≤ 2a + 1` then `t ≤ (a + 1)² ≤ (a + 1)^k`, so `t^{1/k} ≤ a + 1`.

Source: https://math.stackexchange.com/questions/2776475
-/

namespace OMA.S_mse_2776475

theorem main : ∀ (k : ℕ) (a : ℝ) (x : ℕ → ℝ), 2 ≤ k → 0 < a → x 0 = a ^ (1 / (k : ℝ)) → (∀ n, x (n + 1) = (a + x n) ^ (1 / (k : ℝ))) → ∃ M : ℝ, ∀ n, x n ≤ M := by
  sorry

end OMA.S_mse_2776475
