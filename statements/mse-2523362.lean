import Mathlib

/-!
# The union of an increasing chain of equivalence relations is an equivalence relation

The question asks: if `α_i` (`i ∈ ℕ`) are equivalence relations on a set `A` with `α_i ⊆ α_{i+1}` for every `i`, prove that their union is an equivalence relation.
Formalized here with relations as predicates `r i : A → A → Prop` and the union as `fun a b => ∃ i, r i a b`.

Source: https://math.stackexchange.com/questions/2523362
-/

namespace OMA.S_mse_2523362

theorem main : ∀ (A : Type) (r : ℕ → A → A → Prop), (∀ i, Equivalence (r i)) → (∀ i a b, r i a b → r (i + 1) a b) → Equivalence (fun a b => ∃ i, r i a b) := by
  sorry

end OMA.S_mse_2523362
