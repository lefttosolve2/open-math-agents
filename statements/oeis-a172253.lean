import Mathlib

/-!
# OEIS A172253: k such that rad(9^k*(9^k - 1)) = 3*(9^k - 1)/4

Source: https://oeis.org/A172253
Credit: @max-otc

Claim: the set of k ≥ 1 such that the squarefree kernel of 9^k*(9^k - 1) equals 3*(9^k - 1)/4 is infinite.
Conventions: offset 1, so k ≥ 1. The squarefree kernel is the product of the distinct prime factors. The division by 4 is exact in ℕ because 4 divides 9^k - 1.
Not stated here: Jasinski's comment about the maximal squarefree kernel of a*b*9^k over a + b = 9^k with gcd(a,b,3)=1. Only the infiniteness conjecture is stated.
-/

namespace OMA.S_oeis_a172253

/-- Squarefree kernel: product of the distinct prime factors. -/
abbrev rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- k is in the sequence: k ≥ 1 and rad(9^k*(9^k-1)) = 3*(9^k-1)/4. -/
abbrev P (k : ℕ) : Prop := 1 ≤ k ∧ rad (9 ^ k * (9 ^ k - 1)) = 3 * (9 ^ k - 1) / 4

theorem main : {k : ℕ | P k}.Infinite := by
  sorry

end OMA.S_oeis_a172253
