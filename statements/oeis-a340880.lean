import Mathlib.Algebra.BigOperators.Intervals

/-!
# OEIS A340880: Bala's conjecture on the row polynomials R(n,q) modulo N

Source: https://oeis.org/A340880, revision 16 (March 8, 2021), Peter Bala.
With x = 1 + q, the n-th row polynomial of the entry is
R(n,q) = Sum_{k = 0..n-1} x^(k*(k+1)/2) * Product_{j = k+1..n-1} (x^j - 1), n >= 1,
as given by the formula section and the Maple program of the entry, which produce the
listed rows. The entry conjectures that for fixed integers q and N the sequence
R(n,q) mod N, n >= 1, is eventually periodic: there are a >= 1 and p >= 1 such that
R(n+p,q) and R(n,q) have the same residue modulo N for every n >= a. The modulus N is
any nonzero integer; for negative N the residue is taken modulo |N|.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, checked with Claude.
-/

namespace OMA.S_oeis_a340880

/-- The row polynomial `R(n,q)` of the entry evaluated at an integer `q`, with `x = 1 + q`:
the sum over `k < n` of `x^(k*(k+1)/2)` times the product over `k < j < n` of `x^j - 1`. -/
def R (n : ℕ) (q : ℤ) : ℤ :=
  ∑ k ∈ Finset.range n, (1 + q) ^ (k * (k + 1) / 2) *
    ∏ j ∈ Finset.Ico (k + 1) n, ((1 + q) ^ j - 1)

theorem main :
    ∀ q N : ℤ, N ≠ 0 →
      ∃ a p : ℕ, 1 ≤ a ∧ 0 < p ∧
        ∀ n : ℕ, a ≤ n → R (n + p) q % N = R n q % N := by
  sorry

end OMA.S_oeis_a340880
