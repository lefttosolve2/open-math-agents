import Mathlib

/-!
# Effective proof search and independent sentences

MathOverflow question 83468 and answer 83486.
https://mathoverflow.net/questions/83468

For an effectively indexed family of sentences of an effective theory such as
ZFC, a successful proof check certifies the sentence or its negation. Soundness
is taken relative to the model in which truth is being decided. An undecidable
truth predicate then requires infinitely many indices for which neither kind
of proof exists.
-/

namespace OMA.S_mo_83468

theorem main : ∀ (truth : ℕ → Prop) (check : ℕ × ℕ → Option Bool),
    Computable check →
    (∀ n k b, check (n, k) = some b → (b = true ↔ truth n)) →
    ¬ ComputablePred truth →
    {n | ∀ k, check (n, k) = none}.Infinite := by
  sorry

end OMA.S_mo_83468
