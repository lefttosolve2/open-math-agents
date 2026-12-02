import Mathlib

/-!
# De Morgan for a finite intersection

The question asks: whether `(⋂ Uᵢ)ᶜ = ⋃ Uᵢᶜ` for finitely many sets.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1986136
-/

namespace OMA.S_mse_1986136

theorem main : ∀ (α : Type) (n : ℕ) (U : Fin n → Set α), (⋂ i, U i)ᶜ = ⋃ i, (U i)ᶜ := by
  sorry

end OMA.S_mse_1986136
