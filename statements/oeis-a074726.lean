import Mathlib

/-!
# A074726: indices of abundant Fibonacci numbers

Source: https://oeis.org/A074726
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that `σ(F(k)) > 2·F(k)`, where
`F(k)` is the `k`-th Fibonacci number.

Conjecture (M. Farrokhi D. G., verbatim in the entry): "sigma(F(n)) >
2*F(n) if and only if F(n) is a Zumkeller number except for n = 12.
Verified for n <= 371."

## Encoding

* `F n = Nat.fib n`; `σ n = n.divisors.sum id`.
* `Zumkeller n`: the divisors of `n` split into two disjoint sets of
  equal sum, equivalently some `A ⊆ n.divisors` has
  `2 * (A.sum id) = σ(n)`. This requires `σ(n)` even; e.g. `F 12 = 144`
  has `σ = 403`, odd, so `144` is abundant but not Zumkeller - the
  stated exception.
* The quantifier is over `n ≥ 1`: `F 0 = 0` is degenerate (`σ 0 = 0`,
  and `0` satisfies the split-sum condition vacuously), and the
  sequence indexes Fibonacci numbers from `F 1` on.
-/

namespace OMA.S_oeis_a074726

/-- `n` is Zumkeller: some set `A` of divisors of `n` sums to half of
`σ(n)` (its complement then sums to the other half). -/
def Zumkeller (n : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ n.divisors ∧ (A.sum id) * 2 = n.divisors.sum id

/-- The conjecture in A074726: for `n ≥ 1`, `F(n)` is abundant iff
`F(n)` is Zumkeller, with `n = 12` the unique exception. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((2 * Nat.fib n < (Nat.fib n).divisors.sum id ↔
        Zumkeller (Nat.fib n)) ↔ n ≠ 12) := by
  sorry

end OMA.S_oeis_a074726
