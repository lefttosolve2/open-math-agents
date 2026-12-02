import Mathlib

/-!
# Equal cardinalities give equal cardinalities of products

The question asks for a proof that if `|A| = |B|` and `|C| = |D|` then `|A × C| = |B × D|`.
Formalized here: if there are bijections `A ≃ B` and `C ≃ D`, there is a bijection `A × C ≃ B × D`.

Source: https://math.stackexchange.com/questions/1699147
-/

namespace OMA.S_mse_1699147

theorem main : ∀ (A B C D : Type), Nonempty (A ≃ B) → Nonempty (C ≃ D) →
    Nonempty (A × C ≃ B × D) := by
  sorry

end OMA.S_mse_1699147
