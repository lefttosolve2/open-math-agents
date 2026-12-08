import Mathlib

/-!
# OEIS A190846

Source: https://oeis.org/A190846
Credit: @ckpxgfnksd-max

For A = 1 and B = n, the sequence rounds rad(n(n+1))/(n+1) to the nearest
integer. The published table breaks ties toward the even integer. For example,
at n = 147 the exact ratio is 21/2 and the table gives 10.
-/

namespace OMA.S_oeis_a190846

def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- The sequence is indexed from 1. -/
def a (n : ℕ) : ℕ :=
  let c := n + 1
  let rad := radical (n * c)
  let q := rad / c
  let r := rad % c
  if c < 2 * r ∨ (c = 2 * r ∧ Odd q) then q + 1 else q

/-- Twice the distance from the rational to the integer, in units of 1/(n+1). -/
def twiceError (n k : ℕ) : ℕ :=
  2 * Nat.dist (radical (n * (n + 1))) ((n + 1) * k)

theorem main : ∀ n k : ℕ, 1 ≤ n →
    (a n = k ↔ twiceError n k < n + 1 ∨ (twiceError n k = n + 1 ∧ Even k)) := by
  sorry

end OMA.S_oeis_a190846
