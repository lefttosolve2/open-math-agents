import Mathlib

/-!
# A333093: a(n) is the n-th order Taylor polynomial (centered at 0) of c(x)^n evaluated at x = 1,
where c(x) = (1 - sqrt(1 - 4*x))/(2*x) is the o.g.f. of the Catalan numbers A000108.

Source: https://oeis.org/A333093 (Peter Bala, Mar 07 2020)
Credit: @trnorga

Data (offset 0): 1, 2, 8, 41, 232, 1377, 8399, 52138, 327656, 2077934, ...

The closed form used for `a` is the one recorded in the entry (Seiichi Manyama, Jun 29 2026),
the case l = 1, m = 2, c = 2, r = s = 1 of the family stated there:

  a(n) = Sum_{k = 0..n} (binomial(n + 2k - 1, k) - binomial(n + 2k - 1, k - 1)),

with the entry's convention binomial(N, j) = 0 for j < 0.  It is derived there from the
generating function identity for the sequence, and it reproduces every term of the entry:
agreement with the b-file was checked for all 23 published terms n = 0..22.  Every summand is a
difference of two binomials with the same upper index and lower indices k and k - 1, so it is a
natural number (the ratio of consecutive binomials is (n + k)/k > 1); no truncated subtraction
occurs for n >= 1.  At n = 0 the index n + 2k - 1 truncates to 0, where `Nat.choose 0 0 = 1`
matches the entry's convention binomial(-1, 0) = 1, giving a(0) = 1 as in the data.

The entry proves the Gauss congruences a(n*p^k) == a(n*p^(k-1)) (mod p^k) for every prime p; that
part is NOT the conjecture and is not stated here.  The conjecture is the mod p^(3k) strengthening
for primes p >= 5.  The entry's `more generally, for each integer m` variant (A333091, A333092,
A333094, A333095, A333096, A333097) is a separate claim and is not part of this statement.
-/

namespace OMA.S_oeis_a333093

/-- A333093: `a n = Sum_{k = 0..n} (C(n + 2k - 1, k) - C(n + 2k - 1, k - 1))`, the value at
x = 1 of the n-th order Taylor polynomial of `c(x)^n`, `c` the o.g.f. of the Catalan numbers. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose (n + 2 * k - 1) k - (if k = 0 then 0 else Nat.choose (n + 2 * k - 1) (k - 1)))

/-- The supercongruence conjecture of A333093: for every prime p >= 5 and all positive integers
n and k, `a(n*p^k) == a(n*p^(k-1))` modulo `p^(3k)`. -/
theorem main : ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    Int.ModEq ((p : ℤ) ^ (3 * k)) (a (n * p ^ k) : ℤ) (a (n * p ^ (k - 1)) : ℤ) := by
  sorry

end OMA.S_oeis_a333093
