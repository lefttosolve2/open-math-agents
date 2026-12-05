import Mathlib

/-!
# A continuous f : ℝᵏ → ℝ unbounded in both directions is onto ℝ

The question: let `f : ℝᵏ → ℝ` be continuous and unbounded in both directions (above and below). Show `f(ℝᵏ) = ℝ`. Here `ℝᵏ` is `Fin k → ℝ`. For any `y`, pick `a` with `f a < y` and `b` with `y < f b`; since `ℝᵏ` is connected, the intermediate value theorem gives `x` with `f x = y`.

Source: https://math.stackexchange.com/questions/692700
-/

namespace OMA.S_mse_692700

theorem main : ∀ (k : ℕ) (f : (Fin k → ℝ) → ℝ), Continuous f → (∀ M : ℝ, ∃ x, M < f x) → (∀ M : ℝ, ∃ x, f x < M) → Function.Surjective f := by
  sorry

end OMA.S_mse_692700
