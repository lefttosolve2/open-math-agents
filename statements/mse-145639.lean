import Mathlib

/-!
# A continuous bijection ℝ → ℝ has a continuous inverse

The question: prove that a continuous bijection `f : ℝ → ℝ` is a homeomorphism. Stated: there is a continuous `g : ℝ → ℝ` with `g ∘ f = id` and `f ∘ g = id`. A continuous injection of `ℝ` is strictly monotone; a strictly increasing surjection is an order isomorphism, whose inverse is continuous (for a decreasing `f`, apply this to `−f`).

Source: https://math.stackexchange.com/questions/145639
-/

namespace OMA.S_mse_145639

theorem main : ∀ f : ℝ → ℝ, Continuous f → Function.Bijective f → ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  sorry

end OMA.S_mse_145639
