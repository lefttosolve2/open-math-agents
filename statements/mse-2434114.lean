import Mathlib

/-!
# R is symmetric and transitive iff R = R⁻¹ ∘ R

The question asks to prove that a relation `R` is symmetric and transitive if and only if `R = R⁻¹ ∘ R`.
Formalized here with composition read right to left, so `(x, y) ∈ R⁻¹ ∘ R` means `∃ z, x R z ∧ z R⁻¹ y`, that is `∃ z, x R z ∧ y R z`.

Source: https://math.stackexchange.com/questions/2434114
-/

namespace OMA.S_mse_2434114

theorem main : ∀ (A : Type) (R : A → A → Prop), ((∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z)) ↔ (∀ x y, R x y ↔ ∃ z, R x z ∧ R y z) := by
  sorry

end OMA.S_mse_2434114
