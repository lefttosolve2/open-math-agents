import Mathlib

/-!
# If f(x) ≤ g(y) for all x, y in D, then sup f ≤ inf g

The question: let `f, g : D → ℝ` with `D` nonempty, and suppose `f(x) ≤ g(y)` for all `x, y ∈ D`. Show `sup f ≤ inf g`. Each `g(y)` is an upper bound of `f`, so `sup f ≤ g(y)` for every `y`, and then `sup f` is a lower bound of `g`. (The hypothesis makes `f` bounded above and `g` bounded below.)

Source: https://math.stackexchange.com/questions/683443
-/

namespace OMA.S_mse_683443

theorem main : ∀ (D : Type) [Nonempty D] (f g : D → ℝ), (∀ x y, f x ≤ g y) → (⨆ x, f x) ≤ ⨅ y, g y := by
  sorry

end OMA.S_mse_683443
