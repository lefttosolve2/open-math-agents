import Mathlib

/-!
# OEIS A193138

Number of square satins of order `n`.

Conjecture (Wolfdieter Lang; proved from Niven, Zuckerman and Montgomery, Theorem 3.22): for
`n ≥ 3`, `a(n)` is the number of primitive representations `n = x^2 + y^2` by nonzero, distinct
squares, with order and signs ignored; that is, the number of coprime pairs `0 < x < y` with
`x^2 + y^2 = n`.

Source: https://oeis.org/A193138

Statement fix: an earlier version defined `a n` as the number of these representations, so that
the statement was true by `rfl`. Here `a n` counts square satins.

Satins follow Grünbaum and Shephard (Satins and twills, 1980): the satin of order `n` and step `s`
has `1 < s < n - 1` and `s` coprime to `n`; it is a square satin, that is, invariant under a
quarter turn, exactly when `s^2 + 1 ≡ 0 (mod n)`. The satins of steps `s` and `n - s` are mirror
images and are the same satin, and for a square satin they are the only coincidence, so the
number of square satins is half the number of such steps.
-/

namespace OMA.S_oeis_a193138

/-- The steps of the square satins of order `n`. -/
def squareSatinSteps (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 1 (n - 1)).filter fun s => Nat.Coprime s n ∧ (s ^ 2 + 1) % n = 0

/-- The number of square satins of order `n`: steps `s` and `n - s` give the same satin. -/
def a (n : ℕ) : ℕ := (squareSatinSteps n).card / 2

/-- Number of coprime pairs `0 < x < y` whose squares sum to `n`. -/
def primitiveReps (n : ℕ) : ℕ :=
  (Finset.Icc 1 n |>.product (Finset.Icc 1 n) |>.filter fun p =>
    p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2).card

theorem main : ∀ n : ℕ, 3 ≤ n → a n = primitiveReps n := by
  sorry

end OMA.S_oeis_a193138
