import Mathlib

/-!
# If A = I − AB, then B³ = 0 iff A = I − B + B²

The question: `A, B` are square matrices with `A = I − AB`; prove `B³ = 0 ⟺ A = I − B + B²`. Stated for `n × n` matrices over any field. `A(I + B) = I` and `(I − B + B²)(I + B) = (I + B)(I − B + B²) = I + B³`.

Source: https://math.stackexchange.com/questions/3481593
-/

namespace OMA.S_mse_3481593

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A = 1 - A * B → (B ^ 3 = 0 ↔ A = 1 - B + B ^ 2) := by
  sorry

end OMA.S_mse_3481593
