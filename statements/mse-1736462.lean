import Mathlib

/-!
# Resolution example: ((F implies P) or (D implies P)) implies ((F and D) implies P)

The question asks for a resolution proof of `[(F → P) ∨ (D → P)] → [(F ∧ D) → P]`.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/1736462
-/

namespace OMA.S_mse_1736462

theorem main : ∀ F D P : Prop, ((F → P) ∨ (D → P)) → ((F ∧ D) → P) := by
  sorry

end OMA.S_mse_1736462
