import Mathlib

/-!
# R symmetric and R ∘ R a function imply R is a function

The question asks to show that if `R` is a symmetric relation on `A` and `R ∘ R` is a function on `A`, then `R` is a function on `A`.
Formalized here with `(x, z) ∈ R ∘ R` meaning `∃ y, x R y ∧ y R z`, and "is a function on `A`" meaning every `x` is related to exactly one element.

Source: https://math.stackexchange.com/questions/3888131
-/

namespace OMA.S_mse_3888131

theorem main : ∀ (A : Type) (R : A → A → Prop), (∀ x y, R x y → R y x) → (∀ x, ∃! z, ∃ y, R x y ∧ R y z) → ∀ x, ∃! y, R x y := by
  sorry

end OMA.S_mse_3888131
