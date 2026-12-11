import Mathlib

/-!
# a₁ = 3, a_{n+1} = 2aₙ + 5 gives aₙ > 2ⁿ

The question asks: for the sequence with `a_1 = 3` and `a_{n+1} = 2 a_n + 5`, prove by induction that `a_n > 2^n` for all `n ∈ ℕ`.
Formalized here for any integer sequence `a` with those two properties, for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/597484
-/

namespace OMA.S_mse_597484

theorem main : ∀ a : ℕ → ℤ, a 1 = 3 → (∀ n, 1 ≤ n → a (n + 1) = 2 * a n + 5) → ∀ n, 1 ≤ n → a n > 2 ^ n := by
  sorry

end OMA.S_mse_597484
