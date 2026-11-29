import Mathlib

/-!
# A166268: Bisection 2n of A166050.

Status: open conjecture (Antti Karttunen, Oct 13 2009).

Source: https://oeis.org/A166268

A166050(n) = Sum_(i=0..(2n+1)) J(i, 12n+7), J the Jacobi symbol (the height at the 1/6 point of the
Jacobi-bridge of 12n+7), and a(n) = A166050(2n) (offset 0, data 1, 3, 4, 5, 5, 5, 7, ...).
Conjecture (in the entry): a(n) = A166270(n)/2, and also a(n) = A165605(A005843(n)), where
A166270(n) = A165460(2n) (bisection 2n of A165460), A165460(n) = Sum_(i=0..(4n+2)) J(i, 12n+7),
A165605(n) = A165601(3n+1) (trisection 3n+1 of A165601), A165601(n) = Sum_(i=0..(2n+1)) J(i, 4n+3),
and A005843(n) = 2n. The first equation is stated over ℚ.
-/

namespace OMA.S_oeis_a166268

/-- A166050(n) = Sum_(i=0..(2n+1)) J(i, 12n+7). -/
def A166050 (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 2), jacobiSym (i : ℤ) (12 * n + 7)

/-- A165460(n) = Sum_(i=0..(4n+2)) J(i, 12n+7). -/
def A165460 (n : ℕ) : ℤ := ∑ i ∈ Finset.range (4 * n + 3), jacobiSym (i : ℤ) (12 * n + 7)

/-- A165601(n) = Sum_(i=0..(2n+1)) J(i, 4n+3). -/
def A165601 (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 2), jacobiSym (i : ℤ) (4 * n + 3)

/-- a(n) = A166050(2n). -/
def a (n : ℕ) : ℤ := A166050 (2 * n)

/-- A166270(n) = A165460(2n). -/
def A166270 (n : ℕ) : ℤ := A165460 (2 * n)

/-- A165605(n) = A165601(3n+1). -/
def A165605 (n : ℕ) : ℤ := A165601 (3 * n + 1)

/-- A005843(n) = 2n. -/
def A005843 (n : ℕ) : ℕ := 2 * n

theorem main : ∀ n : ℕ, (a n : ℚ) = (A166270 n : ℚ) / 2 ∧ a n = A165605 (A005843 n) := by
  sorry

end OMA.S_oeis_a166268
