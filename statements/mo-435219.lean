import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# The proposed faces in Fischer's two labelled polyhedra

Source: Jens Fischer, *Genus of polyhedron*, MathOverflow 435219 (CC BY-SA).
https://mathoverflow.net/questions/435219/genus-of-polyhedron
The edited net labels a triangle by a triple and a square or pentagon by a
pair. A bridge joins two polygons when the pair is a subset of the triple.
A residual dodecagon uses three triangle edges, three pair-polygon edges,
and six bridges. Recording just the polygons visited gives a six-cycle in
the bipartite incidence graph. The three pair labels determine it up to
cyclic order and reversal. Distinct residual faces cannot use the same
six-cycle, since they would both reuse an edge side bordering a triangle.

We allow any cyclic order on each pair-polygon, so the obstruction applies
in particular to the displayed orders, with or without an orientation on
the ambient closed surface. The Euler counts below refer to the proposed
inventory. The question asks why those counts fail to give the genus.
-/

namespace OMA.S_mo_435219

open Finset

/-- The three pair labels encountered by a residual dodecagon. Collapsing each
original triangle and square or pentagon leaves the six bridging edges as a
cycle in the pair–triple incidence graph. Two successive pair labels determine their
triple by union. Distinct triples exclude a walk confined to one triple. -/
def IsIncidenceHexagon {V : Type} [DecidableEq V] (f : Finset (Finset V)) : Prop :=
  f.card = 3 ∧ (∀ p ∈ f, p.card = 2) ∧
  (∀ p ∈ f, ∀ q ∈ f, p ≠ q → (p ∩ q).Nonempty) ∧ 3 < (f.biUnion id).card

/-- At the triangle `a,b,c`, the side joining the pair vertices `{a,b}` and
`{a,c}` is a corner. A complete family uses every such corner exactly once. -/
def HasTriangleCorners (n : ℕ) (H : Finset (Finset (Finset (Fin n)))) : Prop :=
    (∀ f ∈ H, IsIncidenceHexagon f) ∧
    ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      ∃! f : {f // f ∈ H}, ({a,b} : Finset _) ∈ f.val ∧ ({a,c} : Finset _) ∈ f.val

/-- All corners at triangle polygons can be used by unlabelled residual six-cycles. -/
def AllDodecagons (n : ℕ) : Prop :=
  ∃ H, HasTriangleCorners n H

/-- The transition into and out of the pair-polygon p uses the two incident
triple polygons t and u. The union of two consecutive pairs records their
unique common triple. -/
def PairCorner {n : ℕ} (f : Finset (Finset (Fin n))) (p t u : Finset (Fin n)) : Prop :=
  p ∈ f ∧ ∃ q ∈ f, ∃ r ∈ f, q ≠ p ∧ r ≠ p ∧ q ≠ r ∧ p ∪ q = t ∧ p ∪ r = u

/-- A closed face inventory with the original polygons as disks and all
remaining faces of the proposed kind. The bijection lists the bridge
attachments in cyclic order around p. Consecutive attachments determine
one polygon side, which must border one residual face. At triangles the
analogous condition is HasTriangleCorners. -/
def HasDodecagonalGluing (n : ℕ) : Prop :=
  ∃ H : Finset (Finset (Finset (Fin n))), HasTriangleCorners n H ∧
    ∀ p : Finset (Fin n), p.card = 2 →
      ∃ order : Fin (n - 2) ≃ {b : Fin n // b ∉ p},
        ∀ i j : Fin (n - 2),
          (i.val + 1 = j.val ∨ (i.val + 1 = n - 2 ∧ j.val = 0)) →
          ∃! f : {f // f ∈ H},
            PairCorner f.val p (insert (order i).val p) (insert (order j).val p)

/-- The expanded graph has a separate vertex at every corner of each original polygon. -/
def vertexCount (n : ℕ) : ℕ := 3 * n.choose 3 + (n - 2) * n.choose 2

/-- Count the polygon edges and one connecting edge at each triangular corner. -/
def edgeCount (n : ℕ) : ℕ := vertexCount n + 3 * n.choose 3

/-- The four summands label triangles, original `(n-2)`-gons, proposed dodecagons and any extra faces. -/
abbrev FaceLabel (n extra : ℕ) := Fin (n.choose 3) ⊕ Fin (n.choose 2) ⊕ Fin (n.choose 3) ⊕ Fin extra

/-- Each edge contributes two side incidences in a closed cellular surface, including when both
sides bound the same face. A boundary length counts these incidences with multiplicity. -/
abbrev EdgeSide (n : ℕ) := Fin (edgeCount n) × Bool

def boundaryLength {n extra : ℕ} (boundary : EdgeSide n → FaceLabel n extra)
    (f : FaceLabel n extra) : ℕ := (Finset.univ.filter fun s => boundary s = f).card

/-- Side-count consequences of the proposed polygonal face inventory in a closed embedding.
Every additional face, including a proposed outside face, must use at least one side. -/
def HasFaceInventory (n extra : ℕ) : Prop :=
  ∃ boundary : EdgeSide n → FaceLabel n extra,
    (∀ i, boundaryLength boundary (.inl i) = 3) ∧
    (∀ i, boundaryLength boundary (.inr (.inl i)) = n - 2) ∧
    (∀ i, boundaryLength boundary (.inr (.inr (.inl i))) = 12) ∧
    (∀ i, 0 < boundaryLength boundary (.inr (.inr (.inr i))))

/-- Euler count under the proposed face inventory, before deciding whether it is realizable. -/
def proposedEuler (n extra : ℕ) : ℤ :=
  (vertexCount n : ℤ) - edgeCount n + 2 * (n.choose 3 : ℤ) + (n.choose 2 : ℤ) + extra

theorem main :
    (∀ n : ℕ, n = 6 ∨ n = 7 → ¬ HasDodecagonalGluing n) ∧
    (∀ n extra : ℕ, n = 6 ∨ n = 7 → HasFaceInventory n extra → extra = 0) ∧
    proposedEuler 6 0 = -5 ∧ proposedEuler 7 0 = -14 ∧
    (¬ ∃ g : ℕ, proposedEuler 6 0 = 2 - 2 * (g : ℤ)) ∧
    (∀ g : ℕ, proposedEuler 7 0 = 2 - 2 * (g : ℤ) ↔ g = 8) := by
  sorry

end OMA.S_mo_435219
