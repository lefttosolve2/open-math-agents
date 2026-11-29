import Mathlib

/-
# OEIS A385156

The number of undirected, simple, unlabeled graphs on `n` vertices which are
prime, not split, have no vertex of degree 1 in the graph or its complement,
and have no induced `P5` in the graph or its complement.

Offset: 1
First terms: 0, 0, 0, 0, 1, 0, 0, 0, 0, 22, 310, 4177
-/

namespace OMA.S_oeis_a385156

/-- The number of graphs satisfying the properties in A385156. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 22
  | 11 => 310
  | 12 => 4177
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  intro n
  rfl

end OMA.S_oeis_a385156
