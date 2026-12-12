import Mathlib

/-!
# The identity axiom of a group action is not redundant, but it follows when the maps are injective

The question: in the definition of a group action, is the axiom `e.x = x` redundant given `(gh).x = g.(h.x)`? The asker reasons via a homomorphism `G → Aut(X)`. Stated in two parts. First, the axiom is not redundant: for the one-element group acting on `Bool` by the constant map to `true`, the compatibility law holds but `e.false ≠ false`. Second, if the map `x ↦ e.x` is injective (as it is when each `g` acts by a bijection, the asker's `Aut(X)` setting), then `e.(e.x) = (ee).x = e.x` gives `e.x = x`.

Source: https://math.stackexchange.com/questions/2878247
-/

namespace OMA.S_mse_2878247

theorem main : (∃ (G : Type) (_ : Group G) (X : Type) (f : G → X → X), (∀ g h x, f (g * h) x = f g (f h x)) ∧ ∃ x, f 1 x ≠ x) ∧ ∀ (G : Type) [Group G] (X : Type) (f : G → X → X), (∀ g h x, f (g * h) x = f g (f h x)) → Function.Injective (f 1) → ∀ x, f 1 x = x := by
  sorry

end OMA.S_mse_2878247
