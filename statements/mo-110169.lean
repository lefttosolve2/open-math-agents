import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Interval

/-!
# “Aztec Diamond” analogue for Square-Octagon graph

Source: https://mathoverflow.net/questions/110169

This is the request to construct the entire family of graphs (G_{n,i,j}) for
the square-octagon lattice. The source fixes the fortress height function from
§3.7 of Speyer's *Perfect Matchings and the Octahedron Recurrence*
(https://arxiv.org/abs/math/0402452). The two comparisons in `main` give the
checkerboard orientation of the wrenches and identify the finite coordinate
recipe with the construction of §§3.1 and 3.3, including edge endpoints and the
labels of both closed and open faces.

The face labels are integer pairs. In the dual drawing, the unit cells have
one diagonal each. A primal vertex is one of the two triangles in a dual cell,
identified by the bottom or top horizontal side of that triangle. A primal
edge is named by the lower-left anchor and the direction of its dual segment.
The embedding and the boundary-edge incidences of the open faces are inherited
from this labeled dual drawing. All matching weights in the question are one.

The recipe starts with the taxicab diamond of radius (n-2) and keeps the
height-(-1) squares on the next shell. A signed radius allows the initial
heights as well as all heights strictly above the initial surface.
-/

namespace OMA.S_mo_110169

abbrev Site := ℤ × ℤ
abbrev Vertex := Site × Bool

inductive Direction
  | horizontal | vertical | diagonal
  deriving DecidableEq

instance : Fintype Direction where
  elems := {.horizontal, .vertical, .diagonal}
  complete := by
    intro dir
    cases dir <;> simp

abbrev Edge := Site × Direction

def level (p : Site) : ℤ := p.2 % 2 - p.1 % 2

def distance (c p : Site) : ℤ := |p.1 - c.1| + |p.2 - c.2|

/-- In Speyer's dual rule a rising diagonal is present when the other pair
of opposite corners has unequal heights. -/
def speyerRises (p : Site) : Prop :=
  level (p.1 + 1, p.2) ≠ level (p.1, p.2 + 1)

def fortressRises (p : Site) : Prop := (p.1 + p.2) % 2 = 0

instance (p : Site) : Decidable (fortressRises p) :=
  inferInstanceAs (Decidable ((p.1 + p.2) % 2 = 0))

instance (p : Site) : Decidable (speyerRises p) :=
  inferInstanceAs (Decidable (level (p.1 + 1, p.2) ≠ level (p.1, p.2 + 1)))

/-- The two face labels on the sides of a primal edge. -/
def edgeFaces (rises : Site → Prop) [DecidablePred rises] (e : Edge) : Finset Site :=
  let (p, dir) := e
  match dir with
  | .horizontal => {p, (p.1 + 1, p.2)}
  | .vertical => {p, (p.1, p.2 + 1)}
  | .diagonal =>
    if rises p then {p, (p.1 + 1, p.2 + 1)} else {(p.1 + 1, p.2), (p.1, p.2 + 1)}

/-- The two primal vertices across the corresponding dual segment. The Boolean
is true for the triangle containing the top side of its unit cell. -/
def edgeVertices (rises : Site → Prop) [DecidablePred rises] (e : Edge) : Finset Vertex :=
  let (p, dir) := e
  match dir with
  | .horizontal => {(p, false), ((p.1, p.2 - 1), true)}
  | .vertical => {(p, decide (rises p)),
      ((p.1 - 1, p.2), !decide (rises (p.1 - 1, p.2)))}
  | .diagonal => {(p, false), (p, true)}

/-- A subgraph of the labeled ambient graph, with distinguished open and closed faces. -/
structure Shape where
  edges : Set Edge
  vertices : Set Vertex
  closedFaces : Set Site
  openFaces : Set Site
  incidentFaces : Edge → Finset Site
  endpoints : Edge → Finset Vertex

def speyerClosed (n : ℤ) (c : Site) : Set Site :=
  {p | level p < n - distance c p}

def speyerEdges (n : ℤ) (c : Site) : Set Edge :=
  {e | ∃ p ∈ edgeFaces speyerRises e, p ∈ speyerClosed n c}

/-- Speyer §3.3, in the dual coordinates of §3.1. An open face has both
a retained edge and an omitted edge on its boundary. -/
def speyerShape (n : ℤ) (c : Site) : Shape where
  edges := speyerEdges n c
  vertices := {v | ∃ e ∈ speyerEdges n c, v ∈ edgeVertices speyerRises e}
  closedFaces := speyerClosed n c
  openFaces := {p |
    (∃ e ∈ speyerEdges n c, p ∈ edgeFaces speyerRises e) ∧
      (∃ e ∉ speyerEdges n c, p ∈ edgeFaces speyerRises e)}
  incidentFaces := edgeFaces speyerRises
  endpoints := edgeVertices speyerRises

def window (n : ℤ) (c : Site) : Finset Site :=
  (Finset.Icc (c.1 - n) (c.1 + n)).product (Finset.Icc (c.2 - n) (c.2 + n))

def keepFace (n : ℤ) (c p : Site) : Prop :=
  distance c p ≤ n - 2 ∨ (distance c p = n - 1 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)

instance (n : ℤ) (c p : Site) : Decidable (keepFace n c p) :=
  inferInstanceAs (Decidable
    (distance c p ≤ n - 2 ∨ (distance c p = n - 1 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)))

def fortressClosed (n : ℤ) (c : Site) : Finset Site :=
  (window n c).filter (keepFace n c)

def fortressEdges (n : ℤ) (c : Site) : Finset Edge :=
  ((window n c).product Finset.univ).filter fun e =>
    ((edgeFaces fortressRises e).filter (keepFace n c)).Nonempty

/-- Any dual segment incident to a site is anchored at one of these four cells. -/
def incidentCandidates (p : Site) : Finset Edge :=
  ({p, (p.1 - 1, p.2), (p.1, p.2 - 1), (p.1 - 1, p.2 - 1)} : Finset Site).product Finset.univ

def fortressOpen (n : ℤ) (c : Site) : Finset Site :=
  ((fortressEdges n c).biUnion (edgeFaces fortressRises)).filter fun p =>
    ((incidentCandidates p).filter fun e =>
      p ∈ edgeFaces fortressRises e ∧ e ∉ fortressEdges n c).Nonempty

/-- The finite square-octagon graph given by the diamond and shell recipe. -/
def fortressShape (n : ℤ) (c : Site) : Shape where
  edges := fortressEdges n c
  vertices := (fortressEdges n c).biUnion (edgeVertices fortressRises)
  closedFaces := fortressClosed n c
  openFaces := fortressOpen n c
  incidentFaces := edgeFaces fortressRises
  endpoints := edgeVertices fortressRises

theorem main :
    (∀ p : Site,
      (speyerRises p ↔ fortressRises p) ∧
      (level p ≠ level (p.1 + 1, p.2 + 1) ↔ ¬ fortressRises p)) ∧
    (∀ (n : ℤ) (c : Site), (n + c.1 + c.2) % 2 = 0 → level c ≤ n →
      fortressShape n c = speyerShape n c) := by
  sorry

end OMA.S_mo_110169
