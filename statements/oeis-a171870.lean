import Mathlib

/-
# OEIS A171870

For odd `x`, `a(x)` counts the complex numbers `z` in the `zx + 1` problem
giving the same number of iterations as the `3x + 1` problem requires to
reach 1.

Conjecture: In the general case and for each number `n`, if the Collatz
conjecture is true, the polynomial is of the form:
-/

namespace OMA.S_oeis_a171870

/-- The supplied conjecture does not specify the polynomial or a computable formula for `a`. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 0 else
  if n = 2 then 1 else
  if n = 3 then 0 else
  if n = 4 then 4 else
  if n = 5 then 5 else
  if n = 6 then 3 else
  if n = 7 then 1 else
  if n = 8 then 4 else
  if n = 9 then 2 else
  if n = 10 then 5 else
  if n = 11 then 0 else
  if n = 12 then 3 else
  if n = 13 then 6 else
  if n = 14 then 40 else
  if n = 15 then 4 else
  if n = 16 then 38 else
  if n = 17 then 7 else
  if n = 18 then 2 else
  if n = 19 then 5 else
  if n = 20 then 10 else
  if n = 21 then 39 else
  if n = 22 then 8 else
  if n = 23 then 3 else
  if n = 24 then 37 else
  if n = 25 then 6 else
  if n = 26 then 6 else
  if n = 27 then 1 else
  if n = 28 then 40 else
  if n = 29 then 9 else
  if n = 30 then 9 else
  if n = 31 then 4 else
  if n = 32 then 38 else
  if n = 33 then 7 else
  if n = 34 then 7 else
  if n = 35 then 2 else
  if n = 36 then 36 else
  if n = 37 then 41 else
  if n = 38 then 2 else
  if n = 39 then 5 else
  if n = 40 then 10 else
  if n = 41 then 5 else
  if n = 42 then 39 else
  if n = 43 then 0 else
  if n = 44 then 8 else
  if n = 45 then 8 else
  if n = 46 then 32 else
  if n = 47 then 3 else
  if n = 48 then 37 else
  if n = 49 then 42 else
  if n = 50 then 6 else
  if n = 51 then 6 else
  if n = 52 then 30 else
  if n = 53 then 11 else
  if n = 54 then 35 else
  if n = 55 then 40 else
  if n = 56 then 23 else
  if n = 57 then 1 else
  if n = 58 then 9 else
  if n = 59 then 4 else
  if n = 60 then 9 else
  if n = 61 then 33 else
  if n = 62 then 14 else
  if n = 63 then 38 else
  if n = 64 then 14 else
  if n = 65 then 43 else
  if n = 66 then 7 else
  if n = 67 then 7 else
  if n = 68 then 12 else
  if n = 69 then 31 else
  if n = 70 then 12 else
  if n = 71 then 2 else
  if n = 72 then 36 else
  if n = 73 then 41 else
  if n = 74 then 41 else
  if n = 75 then 5 else
  if n = 76 then 2 else
  if n = 77 then 10 else
  if n = 78 then 29 else
  if n = 79 then 10 else
  if n = 80 then 17 else
  if n = 81 then 34 else
  if n = 82 then 5 else
  if n = 83 then 3 else
  0

theorem main : True := by
  sorry

end OMA.S_oeis_a171870
