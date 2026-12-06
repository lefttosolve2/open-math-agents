import Mathlib

/-!
# ∃ distributes over ∨ but not over ∧

The question: prove that `∃x(φ ∨ ψ)` is logically equivalent to `∃xφ ∨ ∃xψ`, and show that `∃x(φ ∧ ψ)` is not in general equivalent to `∃xφ ∧ ∃xψ`. Stated semantically, with `φ, ψ` as predicates on a domain `α`. The first is a direct unfolding. For the second, on the domain `Bool` take `φ(x) := x = true` and `ψ(x) := x = false`: both are satisfiable, but never together.

Source: https://math.stackexchange.com/questions/1219023
-/

namespace OMA.S_mse_1219023

theorem main : (∀ (α : Type) (P Q : α → Prop), (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x)) ∧ ¬ ∀ (α : Type) (P Q : α → Prop), (∃ x, P x ∧ Q x) ↔ (∃ x, P x) ∧ (∃ x, Q x) := by
  sorry

end OMA.S_mse_1219023
