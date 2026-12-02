import Mathlib

/-!
# A372283: the Collatz conjecture in array form

`%N A372283` reads: "Array read by upward antidiagonals: A(n, k) = R(A(n-1, k)) for n > 1,
k >= 1; A(1, k) = 2*k-1, where Reduced Collatz function R(n) gives the odd part of 3n+1."

`%C A372283` states: "Collatz conjecture is equal to the claim that in each column 1 will
eventually appear."

So column `k` of the array is the orbit of `2k-1` under the reduced Collatz map `R`, and the
claim is that every such orbit reaches `1`. Note that every odd positive integer is `2k-1` for
some `k >= 1`, so this is exactly the Collatz conjecture for odd starting values (the even ones
are trivial: `R` divides out the powers of two).

Source: https://oeis.org/A372283
-/

namespace OMA.S_oeis_a372283

/-- The odd part of a natural number: divide out every factor of `2`. -/
def oddPart (m : ℕ) : ℕ :=
  if m = 0 then 0 else if m % 2 = 0 then oddPart (m / 2) else m
termination_by m
decreasing_by
  rename_i hne _
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by norm_num)

/-- Reduced Collatz function: the odd part of `3n + 1`. -/
def R (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- Column `k` of A372283: the iterates of `R` starting from `2k - 1`, indexed so that
`A 1 k = 2k - 1` is the first row. -/
def A (n k : ℕ) : ℕ := R^[n - 1] (2 * k - 1)

/-- A372283: in every column of the array, `1` eventually appears. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ A n k = 1 := by
  sorry

end OMA.S_oeis_a372283
