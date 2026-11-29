import Mathlib

/-!
# A325819: a(n) = A324213(A228058(n)).

Source: https://oeis.org/A325819

Formalizes the open claim recorded in the comments of OEIS A325819 (2019):
if a(n) > 2 for all n, then there are no odd perfect numbers. The implication
itself is a consequence of two recorded facts: every odd perfect number (if
any exist) belongs to A228058 (Euler's criterion), and A324213 takes the
value 2 at every perfect number (a formula on A324213). The open statement
is therefore that every term of A325819 is strictly greater than 2.

A228058 is the sequence of odd numbers of the form p^(1+4k) * r^2, where p
is a prime of the form 1+4m, r > 1, and gcd(p, r) = 1. A324213(n) is the
number of k with 0 ≤ k ≤ sigma(n) such that n-k and n-(sigma(n)-k) are
coprime; the differences are taken in the integers, as on the source
(sigma(n) may exceed n). A228058 is indexed from 1, so the claim is stated
for n ≥ 1.
-/

namespace OMA.S_oeis_a325819

/-- The sum of divisors function `σ(n)`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A324213(n): the number of `k` in `0, …, σ(n)` for which `n - k` and
`n - (σ(n) - k)` are coprime as integers. -/
def A324213 (n : ℕ) : ℕ :=
  ((Finset.range (sigma n + 1)).filter
    (fun k : ℕ => Int.gcd ((n : ℤ) - (k : ℤ)) ((n : ℤ) - ((sigma n : ℤ) - (k : ℤ))) = 1)).card

/-- Euler's shape of an odd perfect number: an odd integer
`p^(1+4k) * r^2` with `p` prime, `p ≡ 1 (mod 4)`, `r > 1`, and
`gcd(p, r) = 1`. -/
def IsA228058 (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧ Nat.Coprime p r ∧
    n = p ^ (1 + 4 * k) * r ^ 2

/-- A228058(n), the n-th such odd Eulerian number (offset 1). -/
noncomputable def A228058 (n : ℕ) : ℕ := Nat.nth IsA228058 (n - 1)

/-- A325819(n) = A324213(A228058(n)). -/
noncomputable def a (n : ℕ) : ℕ := A324213 (A228058 n)

/-- Every term of A325819 is strictly greater than 2. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 2 < a n := by
  sorry

end OMA.S_oeis_a325819
