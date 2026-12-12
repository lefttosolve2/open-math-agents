import Mathlib

/-!
# If f(x f(y)) = f(x) y, then f is an automorphism

The question: let `G` be a group and `f : G → G` with `f(x f(y)) = f(x) y` for all `x, y`; prove that `f` is an isomorphism. Setting `x = 1` gives `f(f(y)) = f(1)y`, so `f` is injective; then `f(f(1)) = f(1)` gives `f(1) = 1` and `f ∘ f = id`, so `f` is bijective, and `f(xy) = f(x f(f(y))) = f(x)f(y)`.

Source: https://math.stackexchange.com/questions/1123219
-/

namespace OMA.S_mse_1123219

theorem main : ∀ (G : Type) [Group G] (f : G → G), (∀ x y, f (x * f y) = f x * y) → Function.Bijective f ∧ ∀ x y, f (x * y) = f x * f y := by
  sorry

end OMA.S_mse_1123219
