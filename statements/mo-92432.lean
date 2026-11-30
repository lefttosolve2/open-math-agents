import Mathlib

/-!
# Distinct zero points of a derivative of 1/p

Source: https://mathoverflow.net/questions/92432
-- Credit: @max-otc

Claim (the asker's conjecture): let `p ∈ ℂ[z]` be a polynomial and `f(z) = 1/p(z)`.
If for some natural number `k > 1` the `k`-th derivative `f^{(k)}(z) = g(z)/h(z)`
(in lowest terms) has a numerator `g` with a zero point, then `g` has at least two
distinct zero points.

Conventions: `p ≠ 0`. Since `g/h` is in lowest terms, the zeros of `g` in `ℂ` are the
points `z` with `p z ≠ 0` at which `f^{(k)}(z) = 0`. The `k`-th derivative is
`iteratedDeriv k (fun z => (p.eval z)⁻¹)`, which near any `z` with `p z ≠ 0` agrees
with the derivative of the genuine function `1/p`.
-/

namespace OMA.S_mo_92432

/-- The set of zero points of the numerator of `(1/p)^{(k)}`: points that are not poles
of `1/p` where the `k`-th derivative of `1/p` vanishes. -/
def zeroSet (p : Polynomial ℂ) (k : ℕ) : Set ℂ :=
  {z : ℂ | p.eval z ≠ 0 ∧ iteratedDeriv k (fun w : ℂ => (p.eval w)⁻¹) z = 0}

theorem main : ∀ (p : Polynomial ℂ), p ≠ 0 → ∀ k : ℕ, 1 < k →
    (zeroSet p k).Nonempty → ∃ a ∈ zeroSet p k, ∃ b ∈ zeroSet p k, a ≠ b := by
  sorry

end OMA.S_mo_92432
