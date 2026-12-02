import Mathlib

/-!
# ∀x P(x) implies ∃x P(x)

The question asks: whether `∀x P(x)` implies `∃x P(x)` (nonempty domain).
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1297521
-/

namespace OMA.S_mse_1297521

theorem main : ∀ (α : Type) [Nonempty α] (P : α → Prop), (∀ x, P x) → ∃ x, P x := by
  sorry

end OMA.S_mse_1297521
