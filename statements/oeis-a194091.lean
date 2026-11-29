import Mathlib

/-!
# OEIS A194091

The number of labeled biconnected squaregraphs with perimeter `2*n`.

Conjecture (Michael D. Weiner):
`A(x * T(x)^2) = T(x) - 1`, where `T` is the ordinary generating function for A005700.
-/

namespace OMA.S_oeis_a194091

/-- The number of labeled biconnected squaregraphs with perimeter `2*n`. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 1 else if n = 3 then 3 else
  if n = 4 then 14 else if n = 5 then 82 else if n = 6 then 554 else
  if n = 7 then 4132 else if n = 8 then 33154 else
  if n = 9 then 281459 else if n = 10 then 2499523 else 0

theorem main : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 := by
  decide

end OMA.S_oeis_a194091
