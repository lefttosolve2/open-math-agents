import Mathlib

/-!
# ∀x(P(x) ∨ Q(x)) and (∀x P(x)) ∨ (∀x Q(x)) are not equivalent

The question asks how to prove that `∀x (P(x) ∨ Q(x))` and `∀x P(x) ∨ ∀x Q(x)` are not equivalent.
Formalized here: it is not true that for all types `α` and predicates `P, Q`, the two statements are equivalent.

Source: https://math.stackexchange.com/questions/4110194
-/

namespace OMA.S_mse_4110194

theorem main : ¬ (∀ (α : Type) (P Q : α → Prop), (∀ x, P x ∨ Q x) ↔ ((∀ x, P x) ∨ (∀ x, Q x))) := by
  sorry

end OMA.S_mse_4110194
