import Mathlib

/-!
# Halving partitions and hyperbinary expansions

Source: https://arxiv.org/abs/2611.01243, Lemma 4
Author: Max A. Alekseyev.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Indices are zero-based: p 0 = n, and q i is the paper's digit q_(i+1).
The recurrence p i = 2 p (i+1) + q i - 1 with q i in {0,1,2}
encodes each allowed rounded halving, and the positive parts sum to n.
Both equations (7) and (8) of Lemma 4 are stated over the integers.
-/
namespace OMA.S_arxiv_2611_01243

theorem main : ∀ (n : ℤ) (k : ℕ) (p q : ℕ → ℤ),
    1 ≤ n → 1 ≤ k → p 0 = n →
    (∀ i < k, 1 ≤ p (i+1) ∧ 0 ≤ q i ∧ q i ≤ 2 ∧ p i = 2*p (i+1)+q i-1) →
    (∑ i ∈ Finset.range k, p (i+1)) = n →
    (∑ i ∈ Finset.range k, q i) + p k = k ∧
    n - 1 = (p k - 1) * 2^k + ∑ i ∈ Finset.range k, q i * 2^i := by
  sorry
end OMA.S_arxiv_2611_01243