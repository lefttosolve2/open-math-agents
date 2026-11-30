import Mathlib

/-!
# OEIS A318314: Denominators of the Dirichlet square root of A068068

Conjectured formula: multiplicative with a(2^e) = 2^A005187(e) and
a(p^e) = 2^A005187(floor(e/2)) for odd primes p.
-/

namespace OMA.S_oeis_a318314

def b (n : ℕ) : ℕ := (n.divisors.filter (fun d => d % 2 = 1 ∧ Nat.gcd d (n / d) = 1)).card

def F : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k + 1, n =>
    if n ≤ 1 then 4 ^ n
    else ((b n : ℤ) * 4 ^ n - ∑ d ∈ Finset.Ico 2 n,
      if d ∣ n then F k d * F k (n / d) * 4 ^ (n - d - n / d) else 0) / 2

def a (n : ℕ) : ℕ := 4 ^ n / Int.gcd (F n n) (4 ^ n)

def A005187 (m : ℕ) : ℕ := (Nat.factorial (2 * m)).factorization 2

theorem main : ∀ n : ℕ, 0 < n → a n = ∏ p ∈ n.primeFactors,
    2 ^ A005187 (if p = 2 then n.factorization p else n.factorization p / 2) := by
  sorry

end OMA.S_oeis_a318314
