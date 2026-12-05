import Mathlib

/-!
# If Σaₙ² and Σbₙ² converge, then Σ|aₙbₙ| converges

The question: prove that `Σ|aₙbₙ|` converges when `Σaₙ²` and `Σbₙ²` converge. Real sequences indexed by `ℕ`; convergence of a nonnegative series is summability. Since `|aₙbₙ| ≤ (aₙ² + bₙ²)/2`, compare with the summable series `Σ(aₙ² + bₙ²)/2`.

Source: https://math.stackexchange.com/questions/939884
-/

namespace OMA.S_mse_939884

theorem main : ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2) → Summable (fun n => b n ^ 2) → Summable (fun n => |a n * b n|) := by
  sorry

end OMA.S_mse_939884
