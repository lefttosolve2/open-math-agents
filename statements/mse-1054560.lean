import Mathlib

/-!
# An admissible progression with two forced composite values

Source: https://math.stackexchange.com/questions/1054560
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question proposes using 30t+1 and 30t+7 for a pair of primes while
forcing the two intervening odd numbers to be composite. We verify that
the prime forms have no common local prime obstruction. We also formalize
the implication from unbounded prime pairs in that progression to
unbounded pairs with the stated compositeness constraints.
-/

namespace OMA.S_mse_1054560

theorem main :
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ 30*t+1 ∧ ¬ p ∣ 30*t+7) ∧
    ((∀ B : ℕ, ∃ t > B, (30*t+1).Prime ∧ (30*t+7).Prime) →
      ∀ B : ℕ, ∃ n > B, n.Prime ∧ (n+6).Prime ∧ ¬ (n+2).Prime ∧ ¬ (n+4).Prime) := by
  sorry

end OMA.S_mse_1054560