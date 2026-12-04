import Mathlib

/-!
# α → β does not entail ∀x.α → ∀x.β

The question asks to prove or refute `α → β ⊨ ∀x.α → ∀x.β`.
Formalized as the refutation: there are predicates `α`, `β` on a structure (here the natural numbers) and a value `a` of `x` such that `α(a) → β(a)` holds but `(∀x, α x) → (∀x, β x)` fails.

Source: https://math.stackexchange.com/questions/4328056
-/

namespace OMA.S_mse_4328056

theorem main : ¬ ∀ (α β : ℕ → Prop) (a : ℕ), (α a → β a) → (∀ x, α x) → ∀ x, β x := by
  sorry

end OMA.S_mse_4328056
