import Mathlib

/-!
# f(x, y) = (2x + 3y, x + 2y) is a bijection of ℝ² with inverse (2x - 3y, -x + 2y)

The question asks to show that `f : ℝ² → ℝ²`, `f(x, y) = (2x + 3y, x + 2y)`, is bijective and to find its inverse.
Formalized here as: `f` is bijective, and `g(x, y) = (2x - 3y, -x + 2y)` satisfies `f ∘ g = id` and `g ∘ f = id`.

Source: https://math.stackexchange.com/questions/549302
-/

namespace OMA.S_mse_549302

theorem main : Function.Bijective (fun p : ℝ × ℝ => (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)) ∧ ∀ p : ℝ × ℝ, (fun p : ℝ × ℝ => (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)) ((fun q : ℝ × ℝ => (2 * q.1 - 3 * q.2, -q.1 + 2 * q.2)) p) = p ∧ (fun q : ℝ × ℝ => (2 * q.1 - 3 * q.2, -q.1 + 2 * q.2)) ((fun p : ℝ × ℝ => (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)) p) = p := by
  sorry

end OMA.S_mse_549302
