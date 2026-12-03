import Mathlib

/-!
# Injective map of a finite set to itself is onto

The question asks: to show a one-to-one function from a finite set to itself is onto.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/366146
-/

namespace OMA.S_mse_366146

theorem main : ∀ (n : ℕ) (f : Fin n → Fin n), Function.Injective f → Function.Surjective f := by
  sorry

end OMA.S_mse_366146
