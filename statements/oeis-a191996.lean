import Mathlib

/-!
# A191996: Numerators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191996
Credit: @bufoproover

For n ≥ 1, let r(n) = A191996(n) / A191997(n), with the numerator and
denominator taken in lowest terms and the denominator positive. If p(j) is
the j-th prime, with p(1) = 2, then r(n) is twice the product of
1 − 1/(p(j) − 1)² over 2 ≤ j ≤ n. The product is empty for n = 1. In Lean,
`Nat.nth Nat.Prime i` is p(i + 1), so the finite product uses 1 ≤ i < n.
The limit is taken through the positive integers using `r (n + 1)` for
natural n starting at zero. ([oeis.org](https://oeis.org/A191996))

As n tends to infinity, these rational partial products, viewed as real
numbers, converge to C(x, x + 2), the constant in the Hardy-Littlewood
(Bateman-Horn) conjecture for the integer polynomials f₁ = x and f₂ = x + 2.
The exact limit is twice the Euler product of 1 − 1/(p − 1)² over the odd
primes p. Its decimal expansion is A114907, and 1.3203236 is an
approximation, not the exact target. This is the limit assertion, not the
conjectural asymptotic for counting twin primes. See Keith Conrad,
Example 1, p. 134, for the constant and the original references. ([oeis.org](https://oeis.org/A191996))
-/

namespace OMA.S_oeis_a191996

open scoped BigOperators Topology

noncomputable def r (n : ℕ) : ℚ :=
  2 * ∏ i ∈ Finset.Ico 1 n, (1 - 1 / ((Nat.nth Nat.Prime i : ℚ) - 1) ^ 2)

noncomputable def hardyLittlewoodConstant : ℝ :=
  2 * tprod (fun p : {p : ℕ // Nat.Prime p ∧ 2 < p} =>
    1 - 1 / ((p.val : ℝ) - 1) ^ 2)

theorem main :
    Filter.Tendsto (fun n : ℕ => (r (n + 1) : ℝ)) Filter.atTop
      (𝓝 hardyLittlewoodConstant) := by
  sorry

end OMA.S_oeis_a191996
