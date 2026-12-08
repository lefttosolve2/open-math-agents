import Mathlib

/-!
# Weierstrass's elliptic function-type zeta function

Source: https://mathoverflow.net/questions/164427
Credit: @SirMacke

The source considers `∑_{m,n ∈ ℤ} 1 / (z + m + nτ)^s` for `z ∈ ℂ ∖ (ℤ + τℤ)` and `Re s > 2`,
and asks: is there a meromorphic (or analytic) continuation to all `s`? (It also asks, less
precisely, about the analytic / branch-cut structure in `z`, a name and references; those parts
are not formalized.)

Formalization choices:
* `τ` lies in the upper half-plane (the usual convention; `τ` and `-τ` give the same lattice).
* `w^s` is the principal branch, Mathlib's `Complex.cpow` (the source does not specify one).
* For `Re s > 2` the double series converges absolutely, so it is a `tsum` over `ℤ × ℤ`.
* We state the weaker of the two alternatives asked: a meromorphic continuation to all of `ℂ`.
-/

namespace OMA.S_mo_164427

theorem main :
    ∀ τ z : ℂ, 0 < τ.im → (∀ m n : ℤ, z ≠ m + n * τ) →
      ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
        ∀ s : ℂ, 2 < s.re → F s = ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s := by
  sorry

end OMA.S_mo_164427
