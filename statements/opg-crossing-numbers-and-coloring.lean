import Mathlib

/-!
# Crossing numbers and coloring (Albertson's conjecture)

Source: https://www.openproblemgarden.org/op/crossing_numbers_and_coloring
Conjecture: M. O. Albertson (2007).
Credit: original statement @trnorga (#42079); corrected statement @JamesSlash.

Albertson's conjecture: every finite graph `G` with chromatic number at least `t`
satisfies `cr G ≥ cr K_t`, where `cr` is the crossing number and `K_t` is the
complete graph on `t` vertices.

## Why this file was corrected

The first version (#42079) counted crossing points, and stated its general-position
conditions, with `Set.ncard`, which is `0` on infinite sets.  Two edges overlapping
along a segment then satisfied every condition, the drawing had `0` crossings, and
`crossingNumber K_t = 0` for every `t` (#47739 proves the old `main` that way,
without using the chromatic number).  The first version also drew an arc for each
*ordered* pair of adjacent vertices, with no relation between the arcs for `(u, v)`
and `(v, u)`, so every edge carried two unrelated arcs.

This version:
* draws exactly one arc per edge: `arc` is indexed by the edges of `G`
  (elements of `G.edgeSet ⊆ Sym2 V`), so the arc does not depend on an orientation;
  its two ends are the images of the edge's two endpoints, in either order;
* asks every arc to be a simple arc (continuous and injective on `[0, 1]`, i.e. a
  homeomorphic image of `[0, 1]`) whose interior contains no vertex;
* asks the interiors of two distinct edges to meet in a *finite* set
  (`Set.Finite`, which is not fooled by infinite sets);
* counts crossings with `Set.encard` (`ℕ∞`-valued, `⊤` on infinite sets) as the
  pairs (unordered pair of distinct edges, common interior point).  A point where
  `k` edge interiors meet is counted `k (k - 1) / 2` times, and a touching point is
  counted too.  This is the usual crossing count: every drawing in the usual sense
  (finitely many proper crossings, no tangencies, no point on three edges) is a
  drawing here with the same count, and a drawing here can be perturbed into the
  usual general position without increasing the count, so the minimum is the
  usual crossing number `cr G`;
* takes `cr G` to be the infimum over all drawings in `ℕ∞`.  For a finite graph
  there is always a drawing (vertices on a parabola, straight edges), every
  drawing has finitely many crossings, and `ℕ∞` is well ordered, so the infimum
  is a minimum and is finite.
-/

namespace OMA.S_opg_crossing_numbers_and_coloring

open Set

variable {V : Type*}

/-- The interior of an arc parametrised on `[0, 1]`: the arc without its two ends. -/
def arcInterior (f : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) := f '' Ioo (0 : ℝ) 1

/-- A drawing of the simple graph `G` in the plane: distinct points for the vertices
and, for every edge (an unordered pair of adjacent vertices), one simple arc joining
the points of its two endpoints, whose interior contains no vertex; the interiors of
two distinct edges meet in finitely many points. -/
structure Drawing (G : SimpleGraph V) where
  /-- The point of the plane assigned to each vertex. -/
  pos : V → ℝ × ℝ
  /-- Distinct vertices are drawn at distinct points. -/
  pos_inj : Function.Injective pos
  /-- The arc drawn for each edge, parametrised on `[0, 1]`. -/
  arc : G.edgeSet → ℝ → ℝ × ℝ
  /-- Every arc is continuous on `[0, 1]`. -/
  arc_cont : ∀ e, ContinuousOn (arc e) (Icc (0 : ℝ) 1)
  /-- Every arc is simple: injective on `[0, 1]`. -/
  arc_inj : ∀ e, InjOn (arc e) (Icc (0 : ℝ) 1)
  /-- The two ends of the arc of an edge are the points of its two endpoints. -/
  arc_ends : ∀ e : G.edgeSet, s(arc e 0, arc e 1) = Sym2.map pos e.1
  /-- The interior of every arc contains no vertex. -/
  arc_avoids : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, arc e t ∉ range pos
  /-- The interiors of two distinct edges meet in finitely many points. -/
  meet_finite : ∀ e f, e ≠ f → (arcInterior (arc e) ∩ arcInterior (arc f)).Finite

/-- The crossings of a drawing: an unordered pair of distinct edges together with a
point lying in the interiors of both. -/
def crossings {G : SimpleGraph V} (D : Drawing G) : Set (Sym2 G.edgeSet × (ℝ × ℝ)) :=
  {c | ¬ c.1.IsDiag ∧ ∀ e ∈ c.1, c.2 ∈ arcInterior (D.arc e)}

/-- The number of crossings of a drawing (finite for a finite graph). -/
noncomputable def crossingCount {G : SimpleGraph V} (D : Drawing G) : ℕ∞ :=
  (crossings D).encard

/-- The crossing number: the least number of crossings over all drawings. -/
noncomputable def crossingNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ D : Drawing G, crossingCount D

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G := by
  sorry

end OMA.S_opg_crossing_numbers_and_coloring
