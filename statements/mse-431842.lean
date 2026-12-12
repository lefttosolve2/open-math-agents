import Mathlib

/-!
# Negating a universal implication gives an existential conjunction

The question asks why the negation of `∀x, T(x) ⇒ G(x)` is `∃x, T(x) ∧ ¬G(x)` and not an existential implication.
Formalized here: for predicates `T G` on the reals, `¬ (∀ x, T x → G x) ↔ ∃ x, T x ∧ ¬ G x`.

Source: https://math.stackexchange.com/questions/431842
-/

namespace OMA.S_mse_431842

theorem main : ∀ T G : ℝ → Prop, (¬ ∀ x : ℝ, T x → G x) ↔ ∃ x : ℝ, T x ∧ ¬ G x := by
  sorry

end OMA.S_mse_431842
