import Mathlib

/-!
# Is a vertex- and edge-transitive polytope already a uniform polytope?

Source: https://mathoverflow.net/questions/322045

A polytope is represented by its finite vertex set. The two transitivity
hypotheses use its Euclidean symmetries.
-/

namespace OMA.S_mo_322045

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A nonempty face is represented by the vertices maximizing a linear
functional. The zero functional includes the whole polytope as a face. -/
def FaceVertices {d : ℕ} (vertices face : Finset (Space d)) : Prop :=
  face.Nonempty ∧ ∃ (f : Space d →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ v ∈ vertices, f v ≤ c) ∧
      (face : Set (Space d)) = {v | v ∈ vertices ∧ f v = c}

/-- An isometry of the affine span of a face extends to the ambient space. -/
def VertexTransitive {d : ℕ} (vertices : Finset (Space d)) : Prop :=
  ∀ u ∈ vertices, ∀ v ∈ vertices, ∃ e : Space d ≃ᵢ Space d,
    e '' (vertices : Set (Space d)) = vertices ∧ e u = v

/-- The endpoints of an edge form a two-element face vertex set. -/
def IsEdge {d : ℕ} (vertices edge : Finset (Space d)) : Prop :=
  FaceVertices vertices edge ∧ edge.card = 2

def EdgeTransitive {d : ℕ} (vertices : Finset (Space d)) : Prop :=
  ∀ A B, IsEdge vertices A → IsEdge vertices B → ∃ e : Space d ≃ᵢ Space d,
    e '' (vertices : Set (Space d)) = vertices ∧ e '' (A : Set (Space d)) = B

/-- The recursive uniformity criterion is expressed using all nonempty faces.
Every face is vertex-transitive, and equal edge lengths make its cyclic
two-dimensional faces regular polygons. -/
def IsUniform {d : ℕ} (vertices : Finset (Space d)) : Prop :=
  (∀ face, FaceVertices vertices face → VertexTransitive face) ∧
    ∀ A B, IsEdge vertices A → IsEdge vertices B →
      Metric.diam (A : Set (Space d)) = Metric.diam (B : Set (Space d))

theorem main :
    ∀ (d : ℕ) (vertices : Finset (Space d)), vertices.Nonempty →
      (∀ v ∈ vertices, FaceVertices vertices {v}) →
      VertexTransitive vertices → EdgeTransitive vertices → IsUniform vertices := by
  sorry

end OMA.S_mo_322045
