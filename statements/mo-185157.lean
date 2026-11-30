import Mathlib

/-!
# The peak count for fair Bernoulli sums

For the independent fair Bernoulli special case asked about in the question,
subsets of {0,...,n-1} encode the 2ⁿ equally likely outcomes. This verifies
that exactly binomial(n,k) outcomes have sum k and that the count is
maximized at k=floor(n/2). Division by 2ⁿ gives the corresponding maximum
point probability; the probability-space construction is not formalized.

Source: https://mathoverflow.net/questions/185157
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_185157

theorem main : ∀ n k : ℕ,
  ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k ∧
  ((Finset.univ : Finset (Fin n)).powersetCard k).card ≤ n.choose (n/2) := by sorry

end OMA.S_mo_185157