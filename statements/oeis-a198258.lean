import Mathlib

/-!
# OEIS A198258: supercongruence conjecture (Peter Bala)

Source: https://oeis.org/A198258

Credit: @max-otc

Claim: with offset 1 (b(m) = a(m-1), so b(1) = 1, b(2) = 7, ...), b(n*p^r) ≡ b(n*p^(r-1)) (mod p^(3*r)) for all positive integers n, r and all primes p ≥ 3.
Conventions: a has OEIS offset 0, a(n) = Sum_{k=0..n} C(n,k)^6 * Sum_{i=0..5} ((n-k)/(k+1))^i (Luschny's h(n,k) formula), computed with exact natural division by (k+1)^5 per term. The shift b(m) = a(m-1) is written as a(n*p^r - 1), with n*p^r ≥ 1.
-/

namespace OMA.S_oeis_a198258

/-- A198258 with offset 0: row sums of A197655, where each term
C(n,k)^6 * Sum_{i<6} (n-k)^i (k+1)^(5-i) / (k+1)^5 is an integer. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k ^ 6 * ∑ i ∈ Finset.range 6, (n - k) ^ i * (k + 1) ^ (5 - i)) / (k + 1) ^ 5

theorem main : ∀ p n r : ℕ, p.Prime → 3 ≤ p → 0 < n → 0 < r →
    Int.ModEq ((p : ℤ) ^ (3 * r)) (a (n * p ^ r - 1) : ℤ) (a (n * p ^ (r - 1) - 1) : ℤ) := by
  sorry

end OMA.S_oeis_a198258
