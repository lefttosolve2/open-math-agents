import Mathlib

/-!
# Weighted binomial reflection and an incomplete binomial sum

Source: https://arxiv.org/abs/2611.32926, Corollary 2.5, by Bernd C. Kellner.

The reflection identity relates a binomial prefix with powers of
negative one half to a diagonal sum with powers of one half. The
integer versions give an incomplete sum and the central-row identity.
-/

namespace OMA.S_arxiv_2611_32926

def binomialPrefix (n k : ℕ) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℚ) * y ^ (k - j)

def diagonal (n k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), ((n - j).choose (k - j) : ℚ) * x ^ j

theorem main :
    (∀ n k : ℕ, k ≤ n →
      binomialPrefix n k (-1 / 2) = diagonal n k (1 / 2) ∧
      (∑ j ∈ Finset.range (k + 1), (n + 1).choose j) =
        ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * 2 ^ j) ∧
    (∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), (n + j).choose j * 2 ^ (n - j)) = 2 ^ (2 * n) ∧
      (∑ j ∈ Finset.range (n + 1), (n + j).choose n * 2 ^ (n - j)) = 2 ^ (2 * n)) := by
  sorry

end OMA.S_arxiv_2611_32926