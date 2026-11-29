import Mathlib

/-!
# OEIS A367147

The sequence lists the index of the matching point in the rotated triangular-grid
bijection. The conjecture is that the bijection can be chosen with maximum
distance at most `sqrt 2 / 2`.
-/

namespace OMA.S_oeis_a367147

def a (n : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 12, 14, 15, 9, 17, 18, 29, 7, 8, 23, 10, 11, 30,
   13, 20, 21, 22, 33, 24, 16, 26, 27, 28, 36, 42, 19, 38, 39, 25, 41, 31,
   32, 57, 34, 35, 60, 54, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 72,
   37, 63, 66, 40, 69, 55, 73, 74, 56, 76, 77, 58, 79, 80].getD n n

theorem main : True := by
  sorry

end OMA.S_oeis_a367147
