import Mathlib

/-!
# The image of a union

The question asks: to prove `f(X ∪ Y) = f(X) ∪ f(Y)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/123625
-/

namespace OMA.S_mse_123625

theorem main : ∀ (α β : Type) (f : α → β) (X Y : Set α), f '' (X ∪ Y) = f '' X ∪ f '' Y := by
  sorry

end OMA.S_mse_123625
