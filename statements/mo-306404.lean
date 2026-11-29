import Mathlib

namespace OMA.S_mo_306404

/-- An edge of a solid polyhedron in `ℝ³`, given by its two endpoints and its interior dihedral angle. -/
structure Edge3D where
  p : EuclideanSpace ℝ (Fin 3)
  q : EuclideanSpace ℝ (Fin 3)
  dihedralAngle : ℝ

/-- Local dihedral-wedge characterization of a genuine polyhedral edge with interior dihedral angle `δ`.
At every interior point `x` of the segment `(p, q)`, in a small ball around `x`, the solid `P`
coincides with a dihedral wedge of angle `δ ∈ (0, 2π) \ {π}` around the edge direction. -/
def IsDihedralEdgeAt (P : Set (EuclideanSpace ℝ (Fin 3)))
    (p q : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) : Prop :=
  p ≠ q ∧ 0 < δ ∧ δ < 2 * Real.pi ∧ δ ≠ Real.pi ∧
  ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 3),
    ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧
    inner ℝ v₁ v₂ = 0 ∧
    inner ℝ v₁ (q - p) = 0 ∧
    inner ℝ v₂ (q - p) = 0 ∧
    ∀ x ∈ openSegment ℝ p q,
      ∃ r₀ > 0, ∀ t r α : ℝ,
        0 ≤ r → 0 ≤ α → α < 2 * Real.pi →
        t ^ 2 + r ^ 2 < r₀ ^ 2 →
        (x + t • (‖q - p‖⁻¹ • (q - p)) +
          r • (Real.cos α • v₁ + Real.sin α • v₂) ∈ P ↔
          r = 0 ∨ α ≤ δ)

/-- A boundary point `x` of `P` is a flat face point if locally `P` coincides with a closed half-space. -/
def IsFlatFacePoint (P : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧
    ∃ r₀ > 0, ∀ y : EuclideanSpace ℝ (Fin 3),
      ‖y - x‖ < r₀ → (y ∈ P ↔ inner ℝ (y - x) n ≤ 0)

/-- A solid compact connected regular-closed polyhedron in `ℝ³` (convex or concave),
together with its finite sets of vertices and edges. -/
structure Polyhedron3D where
  carrier : Set (EuclideanSpace ℝ (Fin 3))
  isCompact : IsCompact carrier
  nonempty : carrier.Nonempty
  isConnected : IsConnected carrier
  regularClosed : closure (interior carrier) = carrier
  vertices : Finset (EuclideanSpace ℝ (Fin 3))
  edges : Finset Edge3D
  vertices_subset_frontier : ∀ v ∈ vertices, v ∈ frontier carrier
  edge_endpoints_mem : ∀ e ∈ edges, e.p ∈ vertices ∧ e.q ∈ vertices
  edge_disjoint_vertices : ∀ e ∈ edges, ∀ v ∈ vertices, v ∉ openSegment ℝ e.p e.q
  edges_pairwise_disjoint :
    ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.p e₁.q) (openSegment ℝ e₂.p e₂.q)
  edge_dihedral : ∀ e ∈ edges, IsDihedralEdgeAt carrier e.p e.q e.dihedralAngle
  frontier_decomp :
    ∀ x ∈ frontier carrier,
      x ∈ vertices ∨
      (∃ e ∈ edges, x ∈ openSegment ℝ e.p e.q) ∨
      IsFlatFacePoint carrier x

/-- Unit vector on `S²` in spherical coordinates `(θ, φ)`. -/
noncomputable def unitVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The caliper diameter (width) of a set `P ⊆ ℝ³` in direction `u`. -/
noncomputable def caliperDiam (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun x => inner ℝ x u) '' P) - sInf ((fun x => inner ℝ x u) '' P)

/-- The average caliper diameter of `P ⊆ ℝ³` across all directions on `S²` (equivalently all rotations). -/
noncomputable def avgCaliperDiam (P : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam P (unitVec θ φ) * Real.sin θ)

/-- Does the formula `∑_{e ∈ E} L_e (π - δ_e) / (4π)` for the average caliper diameter
hold for all concave (non-convex) polyhedra? -/
theorem main :
    ∀ P : Polyhedron3D, ¬ Convex ℝ P.carrier →
      avgCaliperDiam P.carrier =
        (∑ e ∈ P.edges, ‖e.q - e.p‖ * (Real.pi - e.dihedralAngle)) / (4 * Real.pi) := by
  sorry

end OMA.S_mo_306404
