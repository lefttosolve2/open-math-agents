import Mathlib

/-!
# f(0) = 5, f(1) = 1, f(n+2) = (2/3) f(n+1) + (1/3) f(n) converges

The question: prove that the sequence with `f(0) = 5`, `f(1) = 1` and `f(n+2) = (2/3) f(n+1) + (1/3) f(n)` converges. Induction gives the closed form `f(n) = 2 + 3(−1/3)ⁿ`, and `(−1/3)ⁿ → 0`.

Source: https://math.stackexchange.com/questions/1978459
-/

namespace OMA.S_mse_1978459

theorem main : ∀ f : ℕ → ℝ, f 0 = 5 → f 1 = 1 → (∀ n, f (n + 2) = 2 / 3 * f (n + 1) + 1 / 3 * f n) → ∃ L, Filter.Tendsto f Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1978459
