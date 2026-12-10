import Mathlib

/-!
# Do homological holes with unit coefficients correspond to polyhedra?

Source: https://mathoverflow.net/questions/271472
Credit: @nlhoahiep

Question, as the source states it: "Let $T$ be a set of triangles in an abstract simplicial
complex, with orientation of the triangles chosen such that $\partial(\sum_{t \in T} t) = 0$
where the boundary operator is as usual, and we consider coefficients in $\mathbb{Z}$. Let $S$
be the support of $T$, i.e. the set of nodes in the complex that appear in some $t \in T$. Does
there necessarily exist a $3$-dimensional geometric realization of $T$, in the following sense:
Is there a polyhedron $P$ with vertices $N$ and all triangular faces $F$, as well as a map
$\phi : N \to S$ such that $\phi(F) = T$? (where
$\phi(F) = \bigcup_{(a, b, c) \in F} (\phi(a), \phi(b), \phi(c))$) I mean 'polyhedron' here
in the classical sense: a 3d solid with finitely many faces, all of which are 'flat,' such that
only adjacent faces intersect and they do so only at a boundary point or a line. The polyhedron
can be non-convex (although I suspect that this question is equivalent if we restrict to the
convex case)."

Conventions (standard readings, none stated otherwise in the source):
* The ambient abstract simplicial complex is `K : AbstractSimplicialComplex V` over an arbitrary
  vertex type `V : Type u` with `[DecidableEq V]`, and `T : Finset (Finset V)` is a finite
  nonempty set of 3-element faces of `K`. Finiteness is forced by the simplicial chain sum and
  by the polyhedron having finitely many faces; nonemptiness excludes the degenerate empty
  cycle `T = ∅`, since a classical 3D solid polyhedron is nonempty.
* The chosen orientation of each triangle `t ∈ T` is universally quantified data
  `orient : Finset V → V × V × V` assigning an ordering `(a, b, c)` with `{a, b, c} = t`
  (cyclic permutations represent the same orientation and induce the same boundary). The
  simplicial boundary condition `∂(∑ t ∈ T, t) = 0` over `ℤ` is encoded by requiring that for
  every ordered pair `(u, v) : V × V`, the sum of signed edge incidences
  `edgeSign (orient t) u v ∈ {-1, 0, 1}` over `t ∈ T` equals `(0 : ℤ)`.
* The support `S` is `T.biUnion id`, the finite set of vertices appearing in some `t ∈ T`.
* A classical (possibly non-convex) triangulated 3D solid polyhedron in
  `E3 := EuclideanSpace ℝ (Fin 3)` with finite vertex set `N : Finset E3` and finite set of
  triangular faces `F : Finset (Finset E3)` is encoded by `IsTriangulatedPolyhedron P N F`:
  `P` is a compact regular closed set with connected interior (`IsCompact P`,
  `closure (interior P) = P`, `IsConnected (interior P)` — a single bounded nonempty 3D solid
  without dangling lower-dimensional pieces; hollow cavities, and hence a disconnected
  `frontier P`, are allowed so that disjoint unions of cycles are not trivially excluded); `N`
  is the set of vertices of faces in `F`; each `f ∈ F` is a non-degenerate flat triangle
  (`f.card = 3` and `AffineIndependent ℝ ((↑) : f → E3)`); any two faces meet precisely in the
  convex hull of their common vertices (non-adjacent faces are disjoint and adjacent faces meet
  only at a shared vertex or edge); every edge of a face in `F` is shared by exactly two faces
  in `F`; and `frontier P` is the union of the flat triangles `convexHull ℝ (f : Set E3)` for
  `f ∈ F`. Adjacent triangular faces are allowed to be coplanar (a small generic vertex
  perturbation removes coplanarity without breaking the embedding, so this does not change the
  answer).
* The vertex map `φ : N → S` is represented as `φ : E3 → V` satisfying `∀ v ∈ N, φ v ∈ S`
  (equivalent to `N → S` since `T.Nonempty` makes `S` nonempty). Because the source writes
  faces as ordered triples `(a, b, c)` and equips `T` with an orientation `orient`, the
  condition `φ(F) = T` requires both `F.image (fun f => f.image φ) = T` on underlying 3-sets
  (which automatically forces `φ` to be injective on each face `f ∈ F`) and that every
  outward-oriented face `(a, b, c)` of `P` (`IsOutwardOriented P a b c`) maps to the chosen
  orientation of `{φ a, φ b, φ c} ∈ T` up to cyclic rotation, expressed as
  `edgeSign (orient {φ a, φ b, φ c}) (φ a) (φ b) = 1`. (Requiring outward rather than inward
  orientation loses no generality, since reflecting `P` across a plane reverses every face's
  outward orientation; omitting orientation entirely would make the claim trivially true via
  octahedra with cavities.)

`main` states the positive answer.
-/

namespace OMA.S_mo_271472

universe u

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The signed incidence of the directed edge `(u, v)` in the simplicial boundary of the
oriented triangle `(t.1, t.2.1, t.2.2)`: `+1` if `(u, v)` is one of the cyclic edges
`(a, b), (b, c), (c, a)`, `-1` if `(v, u)` is one of those edges, and `0` otherwise. -/
def edgeSign {V : Type u} [DecidableEq V] (t : V × V × V) (u v : V) : ℤ :=
  (if (t.1 = u ∧ t.2.1 = v) ∨ (t.2.1 = u ∧ t.2.2 = v) ∨ (t.2.2 = u ∧ t.1 = v)
    then (1 : ℤ) else 0) -
  (if (t.1 = v ∧ t.2.1 = u) ∨ (t.2.1 = v ∧ t.2.2 = u) ∨ (t.2.2 = v ∧ t.1 = u)
    then (1 : ℤ) else 0)

/-- `IsTriangulatedPolyhedron P N F` asserts that `P ⊆ ℝ³` is a classical (possibly non-convex)
3D solid polyhedron with vertex set `N` and flat triangular faces `F`. -/
def IsTriangulatedPolyhedron (P : Set E3) (N : Finset E3) (F : Finset (Finset E3)) : Prop :=
  IsCompact P ∧
  closure (interior P) = P ∧
  IsConnected (interior P) ∧
  (∀ v : E3, v ∈ N ↔ ∃ f ∈ F, v ∈ f) ∧
  (∀ f ∈ F, f.card = 3 ∧ AffineIndependent ℝ ((↑) : f → E3)) ∧
  (∀ f₁ ∈ F, ∀ f₂ ∈ F,
    convexHull ℝ (f₁ : Set E3) ∩ convexHull ℝ (f₂ : Set E3) =
      convexHull ℝ ((f₁ : Set E3) ∩ (f₂ : Set E3))) ∧
  (∀ f ∈ F, ∀ e ⊆ f, e.card = 2 → ∃! f', f' ∈ F ∧ f' ≠ f ∧ e ⊆ f') ∧
  frontier P = ⋃ f ∈ F, convexHull ℝ (f : Set E3)

/-- `det [b - a, c - a, x - a]`. -/
noncomputable def orientDet (a b c x : E3) : ℝ :=
  Matrix.det (Matrix.of ![fun i => (b - a) i, fun i => (c - a) i, fun i => (x - a) i])

/-- The ordered face `(a, b, c)` is oriented by the outward normal of `P`: near the centroid
of the triangle, `P` is exactly the closed half-space `det [b - a, c - a, x - a] ≤ 0`. -/
def IsOutwardOriented (P : Set E3) (a b c : E3) : Prop :=
  ∃ ε > 0, ∀ x ∈ Metric.ball ((1 / 3 : ℝ) • (a + b + c)) ε, x ∈ P ↔ orientDet a b c x ≤ 0

theorem main :
    ∀ (V : Type u) [DecidableEq V] (K : AbstractSimplicialComplex V) (T : Finset (Finset V))
      (orient : Finset V → V × V × V),
      (∀ t ∈ T, t ∈ K ∧ t.card = 3) →
      T.Nonempty →
      (∀ t ∈ T, ({(orient t).1, (orient t).2.1, (orient t).2.2} : Finset V) = t) →
      (∀ u v : V, ∑ t ∈ T, edgeSign (orient t) u v = 0) →
      let S : Finset V := T.biUnion id
      ∃ (P : Set E3) (N : Finset E3) (F : Finset (Finset E3)) (φ : E3 → V),
        IsTriangulatedPolyhedron P N F ∧
        (∀ v ∈ N, φ v ∈ S) ∧
        F.image (fun f => f.image φ) = T ∧
        (∀ a b c : E3, ({a, b, c} : Finset E3) ∈ F → IsOutwardOriented P a b c →
          edgeSign (orient ({φ a, φ b, φ c} : Finset V)) (φ a) (φ b) = 1) := by
  sorry

end OMA.S_mo_271472
