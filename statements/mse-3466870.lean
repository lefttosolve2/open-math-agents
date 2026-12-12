import Mathlib

/-!
# For every k ≥ 1 some square is a sum of k positive squares

The question: if `a² = b₁² + ⋯ + b_k²` with positive integers `a, bᵢ` (not necessarily distinct), can every positive integer be the value of `k`? Yes. Stated with natural numbers. Induction on `k`: from `a² = Σ bᵢ²` one gets `(5a)² = (4a)² + Σ (3bᵢ)²`, a representation with one more square.

Source: https://math.stackexchange.com/questions/3466870
-/

namespace OMA.S_mse_3466870

theorem main : ∀ k : ℕ, 0 < k → ∃ a : ℕ, 0 < a ∧ ∃ b : Fin k → ℕ, (∀ i, 0 < b i) ∧ a ^ 2 = ∑ i, b i ^ 2 := by
  sorry

end OMA.S_mse_3466870
