import Mathlib

/-!
# Covering the sphere with an approximately planar grid

The conjecture is stated in the edge-length form from the question. A triangulation
is a face-to-face covering by nondegenerate geodesic triangles with minor-arc edges.

Source: https://mathoverflow.net/questions/391508
-/

namespace OMA.S_mo_391508

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- The spherical simplex spanned by the given vertices, obtained by intersecting
their nonnegative linear span with the sphere. The empty face is empty for positive radius. -/
def sphericalFace {m : ℕ} (R : ℝ) (v : Fin m → Ambient)
    (f : Finset (Fin m)) : Set Ambient :=
  {x | x ∈ Metric.sphere (0 : Ambient) R ∧
    ∃ w : f → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : f, w i • v i) = x}

/-- The triangles cover the sphere and intersect precisely in their common faces. -/
def IsTriangulation {m : ℕ} (R : ℝ) (v : Fin m → Ambient)
    (faces : Finset (Finset (Fin m))) : Prop :=
  Function.Injective v ∧
  (∀ i, v i ∈ Metric.sphere (0 : Ambient) R) ∧
  (∀ f ∈ faces, f.card = 3 ∧ LinearIndependent ℝ (fun i : f => v i)) ∧
  (∀ f ∈ faces, ∀ g ∈ faces,
    sphericalFace R v f ∩ sphericalFace R v g = sphericalFace R v (f ∩ g)) ∧
  (∀ x ∈ Metric.sphere (0 : Ambient) R, ∃ f ∈ faces, x ∈ sphericalFace R v f)

/-- The spherical excess of the reference triangle is 4π/n, so its angle is
(π + 4π/n)/3. The spherical cosine rule gives its side length from that angle. -/
noncomputable def referenceLength (R : ℝ) (n : ℕ) : ℝ :=
  let angle := (Real.pi + 4 * Real.pi / (n : ℝ)) / 3
  R * Real.arccos (Real.cos angle / (1 - Real.cos angle))

/-- Count each unordered edge once, including edges shared by two faces. -/
noncomputable def deviantEdgeCount {m : ℕ} (R ε s : ℝ) (v : Fin m → Ambient)
    (faces : Finset (Finset (Fin m))) : ℕ := by
  classical
  exact ((faces.biUnion fun f => f.powersetCard 2).filter fun e =>
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧
      let length := R * InnerProductGeometry.angle (v i) (v j)
      (1 + ε) * s < length ∨ length < (1 - ε) * s).card

theorem main :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ), 20 < n →
        ∀ (R : ℝ), 0 < R →
          ∀ (m : ℕ) (v : Fin m → Ambient) (faces : Finset (Finset (Fin m))),
            IsTriangulation R v faces → faces.card = n →
              ε * Real.sqrt (n : ℝ) ≤
                (deviantEdgeCount R ε (referenceLength R n) v faces : ℝ) := by
  sorry

end OMA.S_mo_391508
