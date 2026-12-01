import Mathlib

/-!
# A279609: Lagarias' criterion — the Riemann hypothesis as a divisor-sum inequality

Source: https://oeis.org/A279609
Credit: @Maticfu

The entry sets `a(k) = floor(H_k + exp(H_k) * log(H_k)) - σ(k)`, where `H_k` is the `k`-th harmonic
number and `σ(k) = A000203(k)` the sum of the divisors of `k`, and records

  "By a theorem of J. C. Lagarias, the Riemann hypothesis is equivalent to the proposition that this
   sequence never takes a negative value."

Lagarias (2002) proved: the Riemann hypothesis holds if and only if `σ(n) ≤ H_n + exp(H_n) log H_n`
for every `n ≥ 1`. Since `σ(k)` is an integer, `floor x ≥ σ(k)` is the same as `x ≥ σ(k)`, so
`a(k) ≥ 0` for all `k ≥ 1` is exactly that inequality; and `H_k = 1 + 1/2 + ... + 1/k` here is
`harmonic k` (`harmonic k = ∑_{i<k} 1/(i+1)`).

`main` is the equivalence, stated for `a` as the entry defines it.
-/

namespace OMA.S_oeis_a279609

open Finset

/-- `a k = floor(H_k + exp(H_k) log H_k) - σ(k)`, the sequence of OEIS A279609. -/
noncomputable def a (k : ℕ) : ℤ :=
  ⌊(harmonic k : ℝ) + Real.exp (harmonic k : ℝ) * Real.log (harmonic k : ℝ)⌋ -
    ((∑ d ∈ Nat.divisors k, d : ℕ) : ℤ)

/-- Lagarias' criterion: the Riemann hypothesis is equivalent to `a k ≥ 0` for every `k ≥ 1`. -/
theorem main : RiemannHypothesis ↔ ∀ k : ℕ, 1 ≤ k → 0 ≤ a k := by
  sorry

end OMA.S_oeis_a279609
