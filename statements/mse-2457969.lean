import Mathlib

/-!
# A ≠ B implies {A} ≠ {B}

The question asks: to prove that `A ≠ B` implies `{A} ≠ {B}`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2457969
-/

namespace OMA.S_mse_2457969

theorem main : ∀ (α : Type) (a b : α), a ≠ b → ({a} : Set α) ≠ {b} := by
  sorry

end OMA.S_mse_2457969
