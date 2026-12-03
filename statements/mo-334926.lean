import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Is my combinatorial set a CW complex?

Source: https://mathoverflow.net/questions/334926

The vertices form a finite lattice. Its Hasse diagram is the graph of vertices and edges.
The nonempty faces are selected lattice intervals, with singletons as vertices and the
two-element cover intervals as edges. The dimensions grade the inclusion poset and
strictly increase under proper inclusion. Intersections are faces, with the empty face
implicit. Strict increase gives the two dimension-equality tests for nonempty intersections.

A realization has exactly the prescribed cells in every dimension. The image of the
attaching sphere of each cell is exactly the union of its proper faces. This encodes
face inclusion and, together with the input intersection property, the prescribed
intersections of closed cells. The question about ordinary CW complexes and the
interpretation motivated by polytopal complexes are both addressed: the data admit a
CW realization, but do not in general admit a regular CW realization. Regularity is
injectivity of the characteristic maps on the closed balls.
-/

namespace OMA.S_mo_334926

open Set Metric Topology

universe u

/-- The finite family of nonempty faces and its dimensions. -/
structure FaceData (V : Type u) [Lattice V] where
  faces : Set (Set V)
  dim : faces → ℕ
  interval : ∀ f : faces, ∃ a b : V, a ≤ b ∧ (f : Set V) = Icc a b
  vertex : ∀ v : V, ({v} : Set V) ∈ faces
  vertex_dim : ∀ f : faces, dim f = 0 ↔ ∃ v : V, (f : Set V) = {v}
  edge : ∀ a b : V, a ⋖ b → Icc a b ∈ faces
  edge_dim : ∀ f : faces, dim f = 1 ↔ ∃ a b : V, a ⋖ b ∧ (f : Set V) = Icc a b
  graded : ∀ ⦃f g : faces⦄, f ⋖ g → dim g = dim f + 1
  dim_lt : ∀ ⦃f g : faces⦄, f < g → dim f < dim g
  inter_mem : ∀ f g : faces, ((f : Set V) ∩ (g : Set V)).Nonempty →
    (f : Set V) ∩ (g : Set V) ∈ faces

/-- A CW structure whose cells and attaching images agree with the labeled faces. -/
structure Matching {V : Type u} [Lattice V] (D : FaceData V)
    {X : Type u} [TopologicalSpace X] (C : Set X) [CWComplex C] (regular : Bool) where
  index : ∀ n, {f : D.faces // D.dim f = n} ≃ RelCWComplex.cell C n
  frontier : ∀ f : D.faces,
    CWComplex.cellFrontier (D.dim f) (index (D.dim f) ⟨f, rfl⟩) =
      ⋃ g : {g : D.faces // g < f},
        CWComplex.closedCell (D.dim g.1) (index (D.dim g.1) ⟨g.1, rfl⟩)
  injective_on_closedBall : regular = true →
    ∀ n (i : RelCWComplex.cell C n), InjOn (RelCWComplex.map n i) (closedBall 0 1)

/-- Existence of a realization on a Hausdorff space. -/
def HasRealization {V : Type u} [Lattice V] (D : FaceData V) (regular : Bool) : Prop :=
  ∃ (X : Type u) (t : TopologicalSpace X) (_ : @T2Space X t) (C : Set X)
    (cw : @CWComplex X t C), Nonempty (@Matching V _ D X t C cw regular)

theorem main :
    (∀ (V : Type u) [Finite V] [Lattice V] (D : FaceData V), HasRealization D false) ∧
    ¬ (∀ (V : Type) [Finite V] [Lattice V] (D : FaceData V), HasRealization D true) := by sorry

end OMA.S_mo_334926
