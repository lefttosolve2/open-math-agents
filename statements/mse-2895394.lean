import Mathlib

/-!
# Simplifying (A ∩ B^c) ∪ (A^c ∩ B^c)^c

The question asks to simplify `(A ∩ Bᶜ) ∪ (Aᶜ ∩ Bᶜ)ᶜ` using the laws of set algebra.
Formalized here: the expression equals `A ∪ B`.

Source: https://math.stackexchange.com/questions/2895394
-/

namespace OMA.S_mse_2895394

theorem main : ∀ (α : Type) (A B : Set α), (A ∩ Bᶜ) ∪ (Aᶜ ∩ Bᶜ)ᶜ = A ∪ B := by
  sorry

end OMA.S_mse_2895394
