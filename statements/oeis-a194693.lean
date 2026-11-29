import Mathlib

/-!
# OEIS A194693

Number of toothpicks or D-toothpicks added at the n-th stage to the
D-toothpick corner structure of A194692.

The entry gives no conjecture lines.
-/

namespace OMA.S_oeis_a194693

def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 2
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 8
  | 7 => 12
  | 8 => 13
  | 9 => 12
  | 10 => 10
  | 11 => 16
  | 12 => 20
  | 13 => 32
  | 14 => 20
  | 15 => 24
  | 16 => 27
  | 17 => 20
  | 18 => 10
  | 19 => 16
  | 20 => 24
  | 21 => 36
  | 22 => 41
  | 23 => 48
  | 24 => 48
  | 25 => 54
  | 26 => 34
  | 27 => 44
  | 28 => 50
  | 29 => 80
  | 30 => 48
  | 31 => 48
  | 32 => 55
  | 33 => 36
  | 34 => 10
  | 35 => 16
  | 36 => 24
  | 37 => 36
  | 38 => 41
  | 39 => 48
  | 40 => 54
  | 41 => 68
  | 42 => 62
  | 43 => 80
  | 44 => 80
  | 45 => 124
  | 46 => 95
  | 47 => 104
  | 48 => 89
  | 49 => 94
  | 50 => 44
  | 51 => 48
  | 52 => 68
  | _ => 0

theorem main : True := by
  trivial

end OMA.S_oeis_a194693
