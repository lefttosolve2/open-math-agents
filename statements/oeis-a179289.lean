import Mathlib

/-!
# A179289: smallest `k` with `prime(k) * 2^n - 1` prime

Source: https://oeis.org/A179289
Credit: @sassmama27

For each `n` the entry lists the smallest index `k` such that `prime(k) * 2^n - 1` is prime,
with `0` when no such `k` exists. The conjecture is that the first term equal to `0` occurs at
`n = 42228`, which corresponds to the first Riesel number `509203`, itself prime.

The statement uses the OEIS's own indexing: `prime(k)` is the `k`-th prime with `prime(1) = 2`,
and the sequence is indexed from `n = 1`.
-/

namespace OMA.S_oeis_a179289

open Classical

noncomputable section

/-- The `k`-th prime, indexed from `1` as in the OEIS entry (`prime(1) = 2`). -/
def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The term `a(n)`: the smallest `k ≥ 1` such that `prime(k) * 2^n - 1` is prime, or `0` if there
is no such `k`. -/
def a (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ (prime k * 2 ^ n - 1).Prime then Nat.find h else 0

/-- `a(42228)` is the first term equal to `0`; every earlier term is nonzero. -/
theorem main : a 42228 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n < 42228 → a n ≠ 0 := by
  sorry

end

end OMA.S_oeis_a179289
