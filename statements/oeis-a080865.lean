import Mathlib

/-!
# OEIS A080865: Order of symmetry groups of n points on the 3-sphere with minimal distance maximized (Tammes problem).

Source: https://oeis.org/A080865

OEIS: conjectured continuation starting at n=15:
3, 16, 4, 2, 2, 12, 1, 1, 1, 24, 3, 2, 4, 1, 1, 6, 5, 6, 3, 2, 1, 4, 2, 24, 1, 3, 1, 10, 1, 2, 1, 2, 1, 24, 2, 12.
-/

namespace OMA.S_oeis_a080865

/-- Terms of A080865 for `n = 4, 5, ...` (offset 4), given as a table. -/
def a (n : ℕ) : ℕ :=
  [24, 12, 48, 6, 16, 12, 4, 10, 120, 8, 8,
   3, 16, 4, 2, 2, 12, 1, 1, 1, 24, 3, 2, 4, 1, 1, 6, 5, 6, 3, 2, 1, 4, 2, 24, 1, 3, 1, 10,
   1, 2, 1, 2, 1, 24, 2, 12].getD (n - 4) 0

theorem main : (List.range 36).map (fun i => a (15 + i)) =
    [3, 16, 4, 2, 2, 12, 1, 1, 1, 24, 3, 2, 4, 1, 1, 6, 5, 6, 3, 2, 1, 4, 2, 24, 1, 3, 1, 10,
     1, 2, 1, 2, 1, 24, 2, 12] := by
  sorry

end OMA.S_oeis_a080865
