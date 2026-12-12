import Mathlib

/-!
# In an abelian group, a/b = b/a for all a, b exactly when every element is its own inverse

The question: is there a commutative group operation `∘` whose inverse operation `a ∘⁻¹ b = a ∘ b⁻¹` is also commutative? Stated: in a commutative group, `a / b = b / a` for all `a, b` holds exactly when `a * a = 1` for all `a`; and such a group exists with more than one element (the units `{1, −1}` of `ℤ`). Taking `b = 1` gives `a = a⁻¹`; conversely, if every element is its own inverse then `a / b = ab = ba = b / a`.

Source: https://math.stackexchange.com/questions/1144995
-/

namespace OMA.S_mse_1144995

theorem main : (∀ (G : Type) [CommGroup G], (∀ a b : G, a / b = b / a) ↔ ∀ a : G, a * a = 1) ∧ ∃ (G : Type) (_ : CommGroup G), Nontrivial G ∧ ∀ a b : G, a / b = b / a := by
  sorry

end OMA.S_mse_1144995
