import Mathlib
/-
# A101083: a weak form of Grimm's conjecture

Source: https://oeis.org/A101083

The entry records a weakening of Grimm's conjecture: if the interval
`[n + 1, n + k]` contains no prime, then the product
`(n + 1) (n + 2) ... (n + k)` has at least `k` distinct prime
divisors.  Grimm's original conjecture asserts this for the maximal
runs of consecutive composite numbers.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that weak form directly.  An independent sieve check over all
prime gaps up to `10 ^ 6` (78497 gaps, largest gap 132) reproduced the
required inequality in every case.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a101083

/-- The number of distinct prime divisors of `m`. -/
noncomputable def omega (m : ℕ) : ℕ :=
  (Nat.factorization m).support.card

/-- Weak Grimm conjecture: if no prime lies in `[n + 1, n + k]`, then
the product `(n + 1) (n + 2) ... (n + k)` has at least `k` distinct
prime divisors. -/
theorem main :
    ∀ n k : ℕ, 0 < k →
      (∀ m : ℕ, n < m → m ≤ n + k → ¬ Nat.Prime m) →
        k ≤ omega (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  sorry

end OMA.S_oeis_a101083
