import Mathlib

/-!
# On periods of the Tribonacci sequence modulo primes

Source: https://arxiv.org/abs/2609.22364, Lemma 1.
Authors: Liam Baker, Florian Luca and Kerry Porrill.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

No prime divides three consecutive Tribonacci numbers. This states
the nonnegative-index case of the paper's integer-indexed sequence,
using its recurrence and initial values.
-/
namespace OMA.S_arxiv_2609_22364

theorem main : ∀ T : ℕ → ℕ, T 0 = 0 → T 1 = 1 → T 2 = 1 →
    (∀ n, T (n+3) = T (n+2) + T (n+1) + T n) →
    ∀ p : ℕ, Nat.Prime p → ∀ n, ¬ (p ∣ T n ∧ p ∣ T (n+1) ∧ p ∣ T (n+2)) := by
  sorry
end OMA.S_arxiv_2609_22364