import Mathlib

/-!
# ∀x ¬φ semantically entails ¬∃x φ

The question asks how to show semantically that `∀x ¬φ ⊨ ¬∃x φ`.
Formalized here: for a predicate `P` on a type `α`, if `P x` fails for every `x` then there is no `x` with `P x`.

Source: https://math.stackexchange.com/questions/2507967
-/

namespace OMA.S_mse_2507967

theorem main : ∀ (α : Type) (P : α → Prop), (∀ x, ¬ P x) → ¬ ∃ x, P x := by
  sorry

end OMA.S_mse_2507967
