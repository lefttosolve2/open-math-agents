import Mathlib

/-!
# A340882: row polynomials of Bala's table

Source: https://oeis.org/A340882
Credit: @marcusbuffett

The n-th row polynomial R(n,q) is defined by OEIS through a formal power series in q.
The entry's formula section gives it in closed form, which we use as the definition:
R(n,q) = Sum_{k=0..n-1} x^(k^2) * Prod_{j=k+1..n-1} (x^(2j) - 1) with x = 1 + q.
For example R(2,q) = 1 + 3q + q^2.

Peter Bala's conjecture: for fixed integers q and N, the sequence (R(n,q) mod N), n >= 1,
is either purely periodic or periodic with a pre-period 1. We read N as a positive
modulus, and pre-period 1 as: periodic from n = 2 onward.
-/

namespace OMA.S_oeis_a340882

/-- The row polynomial R(n,q), evaluated at an integer q. -/
def R (n : ℕ) (q : ℤ) : ℤ :=
  ∑ k ∈ Finset.range n, (1 + q) ^ (k ^ 2) * ∏ j ∈ Finset.Ico (k + 1) n, ((1 + q) ^ (2 * j) - 1)

theorem main : ∀ (q : ℤ) (N : ℕ), 0 < N →
    (∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, 1 ≤ n → R (n + p) q % (N : ℤ) = R n q % (N : ℤ)) ∨
    (∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, 2 ≤ n → R (n + p) q % (N : ℤ) = R n q % (N : ℤ)) := by
  sorry

end OMA.S_oeis_a340882
