import Mathlib

/-!
# Straight-line programs for the solutions of Pell's equation

Source: https://arxiv.org/abs/2609.28649, Lemma 2, growth assertion.
Authors: Bogdan Dumitru and Mihai Prunescu.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The first coordinate X of the Pell solutions satisfies the paper's
recurrence with X₀ = 1 and X₁ ≥ 2. We formalize its growth assertion;
the subsequent inequalities for coordinate sums are not included.
-/
namespace OMA.S_arxiv_2609_28649

theorem main : ∀ X : ℕ → ℤ, X 0 = 1 → 2 ≤ X 1 →
    (∀ n, X (n+2) = 2 * X 1 * X (n+1) - X n) →
    ∀ n ≥ 1, 3 * X n ≤ X (n+1) := by
  sorry
end OMA.S_arxiv_2609_28649