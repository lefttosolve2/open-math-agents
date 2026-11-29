import Mathlib

/-!
# A328030: Maximum determinant of a circulant n × n matrix whose rows are permutations of [1, 2, ..., n].

The conjecture is that this sequence is identical to A309985.
-/

namespace OMA.S_oeis_a328030

def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 18
  | 4 => 160
  | 5 => 2325
  | 6 => 41895
  | 7 => 961772
  | 8 => 26978400
  | 9 => 929587995
  | 10 => 36843728625
  | 11 => 1705290814194
  | 12 => 89802671542272
  | 13 => 5336424046419557
  | 14 => 354379732734283200
  | 15 => 26173529641406219400
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a328030
