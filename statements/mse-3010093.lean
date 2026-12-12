import Mathlib

/-!
# If Σ xᵢ converges absolutely and (yᵢ) is bounded, Σ xᵢyᵢ converges absolutely

The question: let `Σ xᵢ` be absolutely convergent and `(yₙ)` bounded, `|yᵢ| ≤ M`; then `Σ xᵢ yᵢ` is absolutely convergent. The post writes the bound as "for all i there is M"; the statement reads it as one bound `M` for all `i`. Indices start at `0`. Compare `|xᵢ yᵢ| ≤ M |xᵢ|`.

Source: https://math.stackexchange.com/questions/3010093
-/

namespace OMA.S_mse_3010093

theorem main : ∀ x y : ℕ → ℝ, Summable (fun i => |x i|) → (∃ M : ℝ, ∀ i, |y i| ≤ M) → Summable (fun i => |x i * y i|) := by
  sorry

end OMA.S_mse_3010093
