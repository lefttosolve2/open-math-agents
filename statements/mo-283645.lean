import Mathlib

/-!
# 2-complexes which are coarse-grained graphs

Source: https://mathoverflow.net/questions/283645

A finite simplicial 2-complex is geometrically 2-dimensional (a triangulated surface, possibly
with boundary) when every edge belongs to either one or two triangles and the link of every
vertex is connected. A vertex is on the boundary if it lies on some boundary edge (an edge
belonging to exactly one triangle). A 2-complex `K` is `C`-quasi-1-dimensional if there is a
graph `G` and a simplicial map `f : K → G` (sending edges to edges or vertices, and every
triangle to a simplex of `G`, i.e., to at most two vertices) whose point preimages each have
cardinality at most `C`.

The source proposes a wild conjecture: if every vertex of a geometrically 2-dimensional
2-complex `K` lies within graph distance `R` of the boundary, then `K` is `C`-quasi-1-dimensional
for some constant `C` depending only on `R` (not on `K`). We state this conjecture as `main`;
a disproof establishes that it is false.
-/

namespace OMA.S_mo_283645

/-- A finite simplicial 2-complex on vertex type `V`, given by its 1-skeleton and triangles. -/
structure Simplicial2Complex (V : Type) [Fintype V] [DecidableEq V] where
  skeleton : SimpleGraph V
  faces : Finset (Finset V)
  faces_card : ∀ t ∈ faces, t.card = 3
  faces_edges : ∀ t ∈ faces, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → skeleton.Adj u v

/-- The link graph of a vertex `v` in `K`: neighbors of `v`, with `u` and `w` adjacent when
`{v, u, w}` is a triangle of `K`. -/
def linkGraph {V : Type} [Fintype V] [DecidableEq V]
    (K : Simplicial2Complex V) (v : V) :
    SimpleGraph {u : V // K.skeleton.Adj v u} where
  Adj a b := a.1 ≠ b.1 ∧ ({v, a.1, b.1} : Finset V) ∈ K.faces
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, ?_⟩
    have heq : ({v, b.1, a.1} : Finset V) = {v, a.1, b.1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq]
    exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The triangles of `K` incident to the edge `{u, v}`. -/
def incidentFaces {V : Type} [Fintype V] [DecidableEq V]
    (K : Simplicial2Complex V) (u v : V) : Finset (Finset V) :=
  K.faces.filter (fun t => u ∈ t ∧ v ∈ t)

/-- `K` is a finite triangulated surface (possibly with boundary): every edge lies in 1 or 2
triangles, and every vertex has a connected (hence nonempty) link. -/
def IsSurfaceWithBoundary {V : Type} [Fintype V] [DecidableEq V]
    (K : Simplicial2Complex V) : Prop :=
  (∀ u v : V, K.skeleton.Adj u v →
    1 ≤ (incidentFaces K u v).card ∧ (incidentFaces K u v).card ≤ 2) ∧
  (∀ v : V, (linkGraph K v).Connected)

/-- A vertex lies on the boundary of `K` if it is incident to an edge contained in a unique
triangle of `K`. -/
def IsBoundaryVertex {V : Type} [Fintype V] [DecidableEq V]
    (K : Simplicial2Complex V) (v : V) : Prop :=
  ∃ u : V, K.skeleton.Adj v u ∧ (incidentFaces K v u).card = 1

/-- `K` is `C`-quasi-1-dimensional: there exists a graph `G` and a simplicial map `f : K → G`
sending every triangle to at most two vertices, whose fibers each have size at most `C`. -/
def IsQuasiOneDim {V : Type} [Fintype V] [DecidableEq V]
    (K : Simplicial2Complex V) (C : ℕ) : Prop :=
  ∃ (W : Type) (hW : DecidableEq W) (G : SimpleGraph W) (f : V → W),
    letI : DecidableEq W := hW
    (∀ u v : V, K.skeleton.Adj u v → f u = f v ∨ G.Adj (f u) (f v)) ∧
    (∀ t ∈ K.faces, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, f a = f b ∨ f a = f c ∨ f b = f c) ∧
    (∀ w : W, (Finset.univ.filter (fun v : V => f v = w)).card ≤ C)

/-- The wild conjecture of MathOverflow 283645: for every `R`, there is a uniform `C` such that
every finite triangulated surface whose vertices are all within distance `R` of the boundary is
`C`-quasi-1-dimensional. -/
theorem main :
    ∀ R : ℕ, ∃ C : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Simplicial2Complex V),
        IsSurfaceWithBoundary K →
        (∀ v : V, ∃ b : V, IsBoundaryVertex K b ∧ K.skeleton.Reachable v b ∧ K.skeleton.dist v b ≤ R) →
        IsQuasiOneDim K C := by
  sorry

end OMA.S_mo_283645
