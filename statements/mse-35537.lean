import Mathlib

/-!
# {¬P₁ → P₂} proves ¬P₂ → P₁

The question asks to prove `{¬P₁ → P₂} ⊢ (¬P₂ → P₁)` without the deduction theorem.
Formalized here: for propositions `P₁, P₂`, `(¬P₁ → P₂) → (¬P₂ → P₁)`.

Source: https://math.stackexchange.com/questions/35537
-/

namespace OMA.S_mse_35537

theorem main : ∀ P₁ P₂ : Prop, (¬P₁ → P₂) → (¬P₂ → P₁) := by
  sorry

end OMA.S_mse_35537
