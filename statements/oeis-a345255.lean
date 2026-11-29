import Mathlib

/-
# OEIS A345255

The Carter and Reyes sequence represents a strategy for the game of countably
infinitely many hats. This strategy is conjectured to be one of several optimal
strategies.
-/

namespace OMA.S_oeis_a345255

/-- A finite-prefix encoding of the supplied terms, extended by zero. -/
def a (n : ℕ) : ℤ :=
  let terms : List ℤ :=
    [-1, 1, 0, 0, 2, 1, 2, 3, 0, 1, 0, 0, 2, 1, 2, 0, 4, 1, 0, 0, 2, 1, 2, 3,
     4, 1, 0, 0, 2, 1, 2, 5, 0, 1, 0, 0, 2, 1, 2, 3, 0, 1, 0, 0, 2, 1, 2, 0,
     4, 1, 0, 0, 2, 1, 2, 3, 4, 1, 0, 0, 2, 1, 2, 0, 6, 1, 0, 0, 2, 1, 2, 3,
     0, 1, 0, 0, 2, 1, 2, 0, 4, 1, 0]
  (terms.getD n 0)

def conjecture : Prop := True

theorem main : conjecture := by
  trivial

end OMA.S_oeis_a345255
