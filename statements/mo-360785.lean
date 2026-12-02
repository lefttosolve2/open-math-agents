import Mathlib

namespace OMA.S_mo_360785

/-!
For https://mathoverflow.net/questions/360785 find the expected numbers of
one-cell and two-cell chambers in a random diagonal maze, divided by the
number of original grid squares, in the large-grid limit.

A grid entry is true for a rising diagonal and false for a falling one.
A one-cell chamber is a diamond bounded by four diagonals around a lattice
point. A two-cell chamber has six exterior edges. In the middle square the
diagonal must join the two diamond centers: the other diagonal separates
the halves into two chambers. The segment joining the centers is an interior
slit and does not disconnect the chamber. The two-cell pattern below lists
the six boundary squares and the middle square for a rising pair of centers.
Reflection in a vertical line gives the other orientation, reversing every
diagonal. Each component has one bounding box and, for a domino, one
orientation. We sum over boxes contained in a grid of side n+2, so all
counted components are enclosed. Uniform averaging over Boolean grids
models independent fair choices. The MathOverflow answer of Ofer Zeitouni
identifies the one-cell probability and discusses other normalizations.
Credit: @mjkang-estrella
-/

open scoped BigOperators Topology
open Filter

abbrev Cell (n : ℕ) := Fin n × Fin n

def translate {a w N : ℕ} (h : a + w ≤ N + 1) (z : Cell a) (p : Cell w) : Cell N :=
  (⟨z.1.val + p.1.val, by have := z.1.isLt; have := p.1.isLt; omega⟩,
   ⟨z.2.val + p.2.val, by have := z.2.isLt; have := p.2.isLt; omega⟩)

def diamondOffset : Fin 4 → Cell 2 := ![(0,0), (1,0), (0,1), (1,1)]

def diamondWall : Fin 4 → Bool := ![false, true, true, false]

def dominoOffset : Fin 7 → Cell 3 :=
  ![(0,0), (1,0), (0,1), (1,1), (2,1), (1,2), (2,2)]

def dominoWall : Fin 7 → Bool := ![false, true, true, true, true, true, false]

def mirror (p : Cell 3) : Cell 3 := (p.1.rev, p.2)

noncomputable def occurs {k N : ℕ} (g : Cell N → Bool)
    (positions : Fin k → Cell N) (walls : Fin k → Bool) : ℝ :=
  if g ∘ positions = walls then 1 else 0

noncomputable def diamonds (n : ℕ) (g : Cell (n + 2) → Bool) : ℝ :=
  ∑ z : Cell (n + 1), occurs g (translate (by omega) z ∘ diamondOffset) diamondWall

noncomputable def dominoes (n : ℕ) (g : Cell (n + 2) → Bool) : ℝ :=
  ∑ z : Cell n,
    (occurs g (translate (by omega) z ∘ dominoOffset) dominoWall +
     occurs g (translate (by omega) z ∘ mirror ∘ dominoOffset) (Bool.not ∘ dominoWall))

theorem main :
    Tendsto (fun n : ℕ => (𝔼 g, diamonds n g) / ((n : ℝ) + 2)^2) atTop (𝓝 (1/16)) ∧
    Tendsto (fun n : ℕ => (𝔼 g, dominoes n g) / ((n : ℝ) + 2)^2) atTop (𝓝 (1/64)) := by
  sorry

end OMA.S_mo_360785
