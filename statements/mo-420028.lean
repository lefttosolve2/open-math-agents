import Mathlib

/-!
# A supertile made of all unfoldings of the hypercube

Source https://mathoverflow.net/questions/420028 (Joseph O'Rourke, after a question of his
students Elsa Bieger and Heather Robertson).

The cube has 11 edge-unfoldings, and they can be glued edge to edge, each used exactly once,
into supertiles that tile the plane. The 4-dimensional hypercube has 261 face-unfoldings, each a
polycube made of 8 unit cubes (Turney), and Firsching showed that each of them tiles 3-space on
its own. The post asks: can the 261 unfoldings of the hypercube be glued face to face, each used
exactly once, into a supertile that then tiles 3-space monohedrally? The post has no answer;
its only comment suggests looking for a 3-dimensional version of the Conway criterion. We state
the positive answer. A proof of the negation would answer the question in the other direction.

Modelling choices.
* The hypercube is the unit cube [0, 1]^4 in Euclidean 4-space. Its 8 facets are indexed by
  pairs (i, b): facet (i, b) is the set of points of the hypercube whose coordinate i is 1 when
  b is true and 0 when b is false. Two distinct facets share a 2-dimensional square face (a
  ridge) exactly when their coordinate indices differ.
* A face-unfolding cuts the boundary of the hypercube along ridges so that the uncut ridges form
  a spanning tree T of the facet adjacency graph, and then unfolds it into 3-space. We encode
  the result by a development: for each facet a map that preserves distances on that facet,
  such that facets adjacent in T agree on their common ridge and the placed facets have pairwise
  disjoint interiors. For adjacent facets the last condition puts the two cubes on opposite
  sides of their common square, as unfolding does; each placement is then forced by its
  neighbour, so T determines the shape up to an isometry of 3-space. For the other pairs it says
  that the unfolding does not overlap itself, which holds for every unfolding of the hypercube,
  so no unfolding is excluded. The unfolding is the union of the 8 placed facets.
* The 261 unfoldings are counted up to congruence with mirror images identified, as the 11 nets
  of the cube are, so we take the classes of these sets up to all isometries of 3-space,
  rotations and reflections. The number 261 is not used: the supertile must contain exactly one
  piece from each class, and every piece is an unfolding.
* Face to face gluing: after one common isometry every piece is a union of unit cells
  [v, v + 1] of the integer lattice, the pieces have pairwise disjoint interiors, and the
  interior of the supertile is connected, so the pieces are joined through common square faces
  and not only along edges or at points.
* A monohedral tiling of 3-space by the supertile is a sequence of copies of it under isometries
  (proper or improper) that cover space and have pairwise disjoint interiors.
-/

namespace OMA.S_mo_420028

open Set

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def facet (F : Fin 4 × Bool) : Set E4 :=
  {x | (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧ x F.1 = if F.2 then 1 else 0}

def IsDevelopment (T : SimpleGraph (Fin 4 × Bool)) (φ : Fin 4 × Bool → E4 → E3) : Prop :=
  (∀ F, ∀ x ∈ facet F, ∀ y ∈ facet F, dist (φ F x) (φ F y) = dist x y) ∧
    (∀ F G, T.Adj F G → ∀ x ∈ facet F ∩ facet G, φ F x = φ G x) ∧
    ∀ F G, F ≠ G → Disjoint (interior (φ F '' facet F)) (interior (φ G '' facet G))

def IsUnfolding (U : Set E3) : Prop :=
  ∃ (T : SimpleGraph (Fin 4 × Bool)) (φ : Fin 4 × Bool → E4 → E3),
    (∀ F G, T.Adj F G → F.1 ≠ G.1) ∧ T.IsTree ∧ IsDevelopment T φ ∧
      U = ⋃ F, φ F '' facet F

def SameShape (A B : Set E3) : Prop :=
  ∃ e : E3 ≃ᵢ E3, e '' A = B

def cell (v : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (v i : ℝ) ≤ x i ∧ x i ≤ v i + 1}

def IsSupertile (S : Set E3) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set E3),
    (∀ k, IsUnfolding (P k)) ∧
    (∀ U, IsUnfolding U → ∃! k, SameShape U (P k)) ∧
    (∀ k l, k ≠ l → Disjoint (interior (P k)) (interior (P l))) ∧
    (∃ g : E3 ≃ᵢ E3, ∀ k, ∃ C : Finset (Fin 3 → ℤ), g '' P k = ⋃ v ∈ C, cell v) ∧
    IsConnected (interior S) ∧
    S = ⋃ k, P k

def TilesSpace (S : Set E3) : Prop :=
  ∃ g : ℕ → (E3 ≃ᵢ E3),
    (⋃ k, g k '' S) = univ ∧
      ∀ k l, k ≠ l → Disjoint (interior (g k '' S)) (interior (g l '' S))

theorem main : ∃ S : Set E3, IsSupertile S ∧ TilesSpace S := by
  sorry

end OMA.S_mo_420028
