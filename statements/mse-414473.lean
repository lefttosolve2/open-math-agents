import Mathlib

/-!
# If f ∘ g = f for every g : A → A, then f is constant

The question: suppose `A` is a nonempty set, `f : A → A`, and `f ∘ g = f` for all `g : A → A`. Prove that `f` is constant. Taking `g` constant with value `a` gives `f x = f a` for every `x`.

Source: https://math.stackexchange.com/questions/414473
-/

namespace OMA.S_mse_414473

theorem main : ∀ (A : Type*) [Nonempty A] (f : A → A), (∀ g : A → A, f ∘ g = f) → ∃ c, ∀ x, f x = c := by
  sorry

end OMA.S_mse_414473
