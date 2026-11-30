import Mathlib

/-!
# Wronskians and late-growing permutations

Source: https://arxiv.org/abs/2610.08636, Lemma 4.1
Authors: Kian C. Shah and Arthemy V. Kiselev.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For p ≥ 1, the labels 2 through N = 2p, each shifted by p+1,
sum to zero. The sum uses the zero-based index i = j-2 and integer
subtraction.
-/
namespace OMA.S_arxiv_2610_08636

theorem main : ∀ p : ℕ, 1 ≤ p →
    (∑ i ∈ Finset.range (2*p-1), (((i+2 : ℕ) : ℤ) - (p : ℤ) - 1)) = 0 := by
  sorry
end OMA.S_arxiv_2610_08636