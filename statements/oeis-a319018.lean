import Mathlib

/-
# OEIS A319018

Number of ON cells after `n` generations of the two-dimensional automaton based on knight moves.
The listed initial values are `0, 1, 9, 17, 57, 65, 121, 145, 265, ...`.
-/

namespace OMA.S_oeis_a319018

/-- The listed initial values of the sequence, with zero as the offset. -/
def a (n : ℕ) : ℕ :=
  (#[0, 1, 9, 17, 57, 65, 121, 145, 265, 273, 329, 377, 617, 657, 865, 921,
      1201, 1209, 1265, 1313, 1553, 1617, 2001, 2121, 2689, 2745, 3009, 3153,
      3841, 3953, 4513, 4649, 5297, 5305, 5361, 5409, 5649, 5713, 6097, 6233,
      6881, 6953, 7353, 7585, 8713] : Array ℕ)[n]?.getD 0

theorem main : True := by
  trivial

end OMA.S_oeis_a319018
