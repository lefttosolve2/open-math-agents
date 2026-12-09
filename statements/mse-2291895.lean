import Mathlib

/-!
# |f(x) − f(c)| ≤ K|x − c|² for all x, c implies f is constant

The question: given `f : ℝ → ℝ` and `K > 0` with `|f(x) − f(c)| ≤ K|x − c|²` for all real `x, c`, prove `f` is constant. Splitting `[x, y]` at the midpoint `n` times gives `|f(x) − f(y)| ≤ K(x − y)²/2ⁿ` for every `n`, so `f(x) = f(y)`.

Source: https://math.stackexchange.com/questions/2291895
-/

namespace OMA.S_mse_2291895

theorem main : ∀ (f : ℝ → ℝ) (K : ℝ), 0 < K → (∀ x c : ℝ, |f x - f c| ≤ K * |x - c| ^ 2) → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mse_2291895
