import Mathlib

/-!
# The coprime endpoint count for binomial rows
Zhoulin Cui and Zhishan Yang, Theorem 1.1, first identity: if A₁(n) counts
0 ≤ k ≤ n with gcd(n, choose(n,k)) = 1 and S₁(x) sums A₁(n) over positive
n ≤ x, then S₁(x) = 2 floor(x), for x ≥ 1. The separate asymptotic
assertion for d ≥ 2 in the same theorem is not formalized here.

Source: https://arxiv.org/abs/2611.25794, Theorem 1.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25794

def count (n : ℕ) : ℕ :=
  ((Finset.Icc 0 n).filter fun k => Nat.gcd n (Nat.choose n k) = 1).card

noncomputable def total (x : ℝ) : ℕ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, count n

theorem main : ∀ x : ℝ, 1 ≤ x → total x = 2 * ⌊x⌋₊ := by sorry

end OMA.S_arxiv_2611_25794