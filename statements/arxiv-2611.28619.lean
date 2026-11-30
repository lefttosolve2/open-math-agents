import Mathlib

/-!
# Sliding interval coefficients from log-concave cumulative sums

Source: https://arxiv.org/abs/2611.28619, Lemma 2.2 of Detailed coefficient lemmas,
by Zhang Yibo and Zhang Zhanhe.

If the cumulative sums of a nonnegative coefficient sequence with
positive first coefficient are log-concave, then its sliding
interval sums have the stated prefix-to-tail coefficient comparison.
The formulation allows arbitrary nonnegative sequences, including
finite sequences extended by zero.
-/

namespace OMA.S_arxiv_2611_28619

def cumulative (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), p i

def window (p : ℕ → ℝ) (t n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (min t (n + 1)), p (n + 1 - min t (n + 1) + i)

theorem main :
    ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → 0 < p 0 →
      (∀ i, cumulative p (i + 2) * cumulative p i ≤ cumulative p (i + 1) ^ 2) →
      ∀ t k j : ℕ, 2 ≤ t → k ≤ t - 2 → k ≤ j →
        window p t (k + 1) * window p t j ≥ window p t k * window p t (j + 1) := by
  sorry

end OMA.S_arxiv_2611_28619