import Mathlib

/-!
# f ∘ g = id does not make g ∘ f = id

The question asks whether `f ∘ g` being the identity always makes `g` the inverse of `f`, asking for counterexamples.
Formalized here as the negation for functions `ℕ → ℕ`: a left inverse need not be a two-sided inverse.

Source: https://math.stackexchange.com/questions/2003673
-/

namespace OMA.S_mse_2003673

theorem main : ¬ ∀ f g : ℕ → ℕ, f ∘ g = id → g ∘ f = id := by
  sorry

end OMA.S_mse_2003673
