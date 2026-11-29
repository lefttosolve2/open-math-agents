import Mathlib

/-!
# OEIS A178791: Sun's conjectures on alternating Apéry sums

Source: https://oeis.org/A178791
Credit: @max-otc

Claim: Let A_k be the Apéry numbers (A005259). Put a(n) = (1/n) * sum_{k=0}^{n-1} (2k+1)(-1)^k A_k. Then a(n) is an integer for all n ≥ 1, and a(p) ≡ p*(p/3) (mod p^3) for every prime p > 3. Also, for a prime p ≡ 1 (mod 3) with p = x^2 + 3y^2, sum_{k=0}^{p-1} (-1)^k A_k ≡ 4x^2 - 2p (mod p^2); and for a prime p ≡ 2 (mod 3) this sum is ≡ 0 (mod p^2).
Conventions: offset 1; (p/3) is the Jacobi/Legendre symbol jacobiSym p 3; integrality is stated as n dividing the sum, and a uses integer division. The statement is the conjunction of all four parts.
-/

namespace OMA.S_oeis_a178791

/-- Apéry numbers A005259: sum_{k=0..n} (C(n,k) C(n+k,k))^2. -/
def A (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (((n.choose k) * ((n + k).choose k) : ℕ) : ℤ) ^ 2

/-- The sum S(n) = sum_{k=0..n-1} (2k+1)(-1)^k A_k. -/
def S (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) * (-1) ^ k * A k

/-- The sequence a(n) = S(n)/n (integer division; exact when the integrality conjecture holds). -/
def a (n : ℕ) : ℤ := S n / (n : ℤ)

/-- The sum T(n) = sum_{k=0..n-1} (-1)^k A_k. -/
def T (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * A k

theorem main :
    (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ S n) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      a p ≡ (p : ℤ) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 3]) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      T p ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 2 → T p ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a178791
