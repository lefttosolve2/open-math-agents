import Mathlib

/-!
# An arithmetic progression of naturals contains infinitely many composites

The question asks to show that `S = {a, a + d, a + 2d, …}` with `a, d` natural numbers contains infinitely many composite numbers.
Formalized here for `a, d ≥ 1`: the set of `m = a + k·d` with `1 < m` and `m` not prime is infinite.

Source: https://math.stackexchange.com/questions/4305082
-/

namespace OMA.S_mse_4305082

theorem main : ∀ a d : ℕ, 0 < a → 0 < d → Set.Infinite {m : ℕ | (∃ k : ℕ, m = a + k * d) ∧ 1 < m ∧ ¬ Nat.Prime m} := by
  sorry

end OMA.S_mse_4305082
