import Mathlib

/-!
# A transitive and Euclidean relation need not be symmetric

The question asks whether a transitive Euclidean relation is necessarily symmetric.
Formalized here: it is not true that every relation on `ℕ` that is transitive and Euclidean (`R a b → R a c → R b c`) is symmetric.

Source: https://math.stackexchange.com/questions/1954820
-/

namespace OMA.S_mse_1954820

theorem main : ¬ (∀ R : ℕ → ℕ → Prop, Transitive R → (∀ a b c, R a b → R a c → R b c) → Symmetric R) := by
  sorry

end OMA.S_mse_1954820
