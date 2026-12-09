import Mathlib

/-!
# ∃y (∀x P(x) → Q(y)) does not entail ∀x (P(x) → ∃y Q(y))

The question: prove or disprove that `b = ∀x (P(x) → ∃y Q(y))` follows from `a = ∃y (∀x P(x) → Q(y))`. It does not. Counterexample: domain `Bool`, `P(x) ⟺ x = true`, `Q` always false. Then `∀x P(x)` fails, so `a` holds, while `P(true)` holds and `∃y Q(y)` fails.

Source: https://math.stackexchange.com/questions/1811275
-/

namespace OMA.S_mse_1811275

theorem main : ¬ ∀ (α : Type) (P Q : α → Prop), (∃ y, (∀ x, P x) → Q y) → ∀ x, P x → ∃ y, Q y := by
  sorry

end OMA.S_mse_1811275
