import Mathlib

/-!
# For an equivalence relation R on a finite set A there is f : A → ℕ with a R b ⟺ f(a) = f(b)

The question: `A` is a finite set and `R` an equivalence relation on `A`; prove there is a function `f : A → ℕ` with `a R b ⟺ f(a) = f(b)` for all `a, b ∈ A`. The set of equivalence classes is finite, so it injects into `ℕ`; send each element to the number of its class.

Source: https://math.stackexchange.com/questions/1775619
-/

namespace OMA.S_mse_1775619

theorem main : ∀ (A : Type) [Finite A] (R : A → A → Prop), Equivalence R → ∃ f : A → ℕ, ∀ a b : A, R a b ↔ f a = f b := by
  sorry

end OMA.S_mse_1775619
