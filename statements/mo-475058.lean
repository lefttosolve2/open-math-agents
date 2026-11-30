import Mathlib

/-!
# Primes of the form x² + y² with x, y positive

The question asks whether Iwaniec's binary quadratic polynomials that represent infinitely many primes
over `ℤ²` still do so with `x, y` positive. Formalized here: the case of the polynomial `x² + y²`:
it represents infinitely many primes with `x` and `y` positive integers.

Source: https://mathoverflow.net/questions/475058
-/

namespace OMA.S_mo_475058

theorem main : ∀ N : ℕ, ∃ p x y : ℕ, N < p ∧ p.Prime ∧ 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = p := by
  sorry

end OMA.S_mo_475058
