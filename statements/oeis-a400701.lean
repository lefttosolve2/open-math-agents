import Mathlib

namespace OMA.S_oeis_a400701

/-- The six unit displacements in axial coordinates on the triangular
lattice, and the condition that two distinct neighbors are present. -/
def twoNeighbors (S : ℤ → ℤ → Prop) (x y : ℤ) : Prop :=
  let a := S (x-1) y
  let b := S (x+1) y
  let c := S x (y-1)
  let d := S x (y+1)
  let e := S (x-1) (y+1)
  let f := S (x+1) (y-1)
  (a ∧ (b ∨ c ∨ d ∨ e ∨ f)) ∨ (b ∧ (c ∨ d ∨ e ∨ f)) ∨
  (c ∧ (d ∨ e ∨ f)) ∨ (d ∧ (e ∨ f)) ∨ (e ∧ f)

def occupied (length : ℕ) : ℕ → ℤ → ℤ → Prop
  | 0, x, y => y = 0 ∧ 0 ≤ x ∧ x < length
  | n+1, x, y => occupied length n x y ∨ twoNeighbors (occupied length n) x y

noncomputable def pointCount (length n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc (-(n : ℤ)) (length+n : ℤ)).product
    (Finset.Icc (-(n : ℤ)) n)).filter fun p => occupied length n p.1 p.2).card

/-- A374338 starts from two neighboring unit-circle centers. Intersections
of two unit circles centered on the triangular lattice are lattice points,
so this is the same two-neighbor growth rule with a seed of length two.
A400701 starts with five points. Both times count iterations from the seed. -/
theorem main :
    ∀ n : ℕ, 1 < n → pointCount 5 n = pointCount 2 n + 4*n + 7 := by
  sorry

end OMA.S_oeis_a400701
