import Mathlib.Data.Real.Basic

/-!
# A valid edge contraction that destroys a geometric realization

Source: MathOverflow 482894, "Bad" valid edge contractions, by Leo
https://mathoverflow.net/questions/482894 (CC BY-SA 4.0).

We ask for an example in the plane, with the geometry away from the
contracted edge retained. Even the position of the merged vertex may be
chosen freely. This concerns the given geometric complex, not whether
the abstract quotient could be drawn after moving all the other vertices.

A finite one-dimensional complex is specified by its edges, with their
endpoints and the empty face implicit. Labels outside the edges are unused.
The order of the edges and the choice of orientation are immaterial.
For an edge with no common neighbor the link condition holds: removing
the edge and identifying its endpoints leaves a simple complex, with
no other edge collapsing or being identified with another.
-/

namespace OMA.S_mo_482894

abbrev Pt := ℝ × ℝ
abbrev Edge := ℕ × ℕ

def OnSeg (a b z : Pt) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z.1 = a.1 + t * (b.1 - a.1) ∧ z.2 = a.2 + t * (b.2 - a.2)

def Simple (E : List Edge) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧ E.Pairwise (fun e f => e ≠ f ∧ e ≠ f.swap)

def MeetsProperly (p : ℕ → Pt) (e f : Edge) : Prop :=
  ∀ z, OnSeg (p e.1) (p e.2) z → OnSeg (p f.1) (p f.2) z →
    ∃ i, (i = e.1 ∨ i = e.2) ∧ (i = f.1 ∨ i = f.2) ∧ z = p i

/-- Linear edges are nondegenerate and intersect only in common faces. -/
def Geometric (E : List Edge) (p : ℕ → Pt) : Prop :=
  (∀ e ∈ E, p e.1 ≠ p e.2) ∧ E.Pairwise (MeetsProperly p)

/-- Remove the chosen edge and identify its second vertex with its first. -/
def contract (E : List Edge) (e : Edge) : List Edge :=
  let q := fun i => if i = e.2 then e.1 else i
  (E.erase e).map fun f => (q f.1, q f.2)

theorem main :
    ∃ (E : List Edge) (p : ℕ → Pt) (e : Edge),
      e ∈ E ∧ Simple E ∧ Geometric E p ∧ Simple (contract E e) ∧
      ∀ w : Pt, ¬ Geometric (contract E e) (Function.update p e.1 w) := by
  sorry

end OMA.S_mo_482894
