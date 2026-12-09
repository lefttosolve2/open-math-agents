import Mathlib

/-!
# A ring with 1 where (ab)² = (ba)² and 2x = 0 ⟹ x = 0 is commutative

The question: let `R` be a ring with unit element `1` such that `(ab)² = (ba)²` for all `a, b ∈ R`. If in `R`, `2x = 0` implies `x = 0`, show that `R` is commutative. The proof substitutes `b + 1` for `b` to get `a²b = ba²`, then `a + 1` for `a`.

Source: https://math.stackexchange.com/questions/83334
-/

namespace OMA.S_mse_83334

theorem main : ∀ (R : Type*) [Ring R], (∀ a b : R, (a * b) ^ 2 = (b * a) ^ 2) → (∀ x : R, 2 * x = 0 → x = 0) → ∀ a b : R, a * b = b * a := by
  sorry

end OMA.S_mse_83334
