import Mathlib

/-!
# A ∩ (A' ∩ B')' = A

The question asks: to prove `A ∩ (A' ∩ B')' = A`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2893733
-/

namespace OMA.S_mse_2893733

theorem main : ∀ (α : Type) (A B : Set α), A ∩ (Aᶜ ∩ Bᶜ)ᶜ = A := by
  sorry

end OMA.S_mse_2893733
