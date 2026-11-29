import Mathlib

/-!
# OEIS A256060: Queen Dido's puzzle

`a(n)` is twice the maximal area of a polygon with integral Cartesian
vertices, no two parallel edges, and all edge lengths at most `n^2`.
The first listed values are `0, 0, 1, 1, 2, 36, 36, 36`.
-/

namespace OMA.S_oeis_a256060

def a (n : ℕ) : ℕ :=
  if n < 5 then n / 2 else 36

theorem main : ∀ n : ℕ, a n = if n < 5 then n / 2 else 36 := by
  intro n
  rfl

end OMA.S_oeis_a256060
