import Mathlib

/-!
# OEIS A298674

Square matrix read by antidiagonals up. The matrix is associated with
`Sum_{n <= X} MangoldtLambda(n) * MangoldtLambda(n + 2)`.

Conjecture: Row sums of A298824 are found in A298825.
`A298825(n) / n = A298826(n)`.
A298826 appears to be relevant to the heuristic for the twin prime conjecture.
-/

namespace OMA.S_oeis_a298674

/-- The listed signed terms do not specify a formula for later terms. -/
def a (n : ℕ) : ℤ :=
  if n = 1 then 1 else if n = 2 then 1 else if n = 3 then 2 else
  if n = 4 then 1 else if n = 5 then -2 else if n = 6 then -1 else
  if n = 7 then 1 else if n = 8 then 2 else if n = 9 then 2 else
  if n = 10 then 3 else 0

theorem main : True := by
  sorry

end OMA.S_oeis_a298674
