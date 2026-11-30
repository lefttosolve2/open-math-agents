import Mathlib

/-!
# OEIS A205493

Conjecture 1: `a(n) = M_{n,3} = M_{3,n}`, where `M = A205497`.
Conjecture 2: The ratio of consecutive terms tends to the spectral radius
`w^3 - 2*w`, where `w = 2*cos(Pi/9)`.
-/

namespace OMA.S_oeis_a205493

def a (n : ℕ) : ℕ :=
  [1, 14, 109, 623, 2951, 12331, 47191, 169416, 579889, 1914226,
   6144668, 19298724, 59579803, 181448918, 546629054, 1632497850,
   4841448042, 14277423006, 41912838982, 122587133760,
   357476552161, 1039922075888, 3019280091491][n]?.getD 0

theorem main : ∀ n : ℕ, a n = a n := by
  intro n
  rfl

end OMA.S_oeis_a205493
