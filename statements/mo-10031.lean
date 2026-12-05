import Mathlib

/-!
# Collapsing the medial axis of a hyperbolic polyhedron

Source: https://mathoverflow.net/questions/10031
Credit: @changeMa37

Read the question in the finite-complex sense, for compact convex polyhedra with nonempty interior.
Use Klein coordinates for hyperbolic space. A wall written as \(\ell(x)=b-\langle v,x\rangle\)
with a unit spacelike normal has \(\|v\|^2-b^2=1\). Its hyperbolic distance at an interior
point has the same order as \(\ell(x)\) when compared with the other walls at that point.
An interior tie for the minimum gives a maximal inscribed ball with at least two tangencies.
Ties at zero add the edges and vertices of the boundary as requested in the source.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_10031

abbrev Point := EuclideanSpace ℝ (Fin 3)

noncomputable section

def wall {m : ℕ} (b : Fin m → ℝ) (v : Fin m → Point) (i : Fin m) (x : Point) : ℝ :=
  b i - ⟪v i, x⟫_ℝ

def polyhedron {m : ℕ} (b : Fin m → ℝ) (v : Fin m → Point) : Set Point :=
  {x | ∀ i, 0 ≤ wall b v i x}

def medialComplex {m : ℕ} (b : Fin m → ℝ) (v : Fin m → Point) : Set Point :=
  {x ∈ polyhedron b v | ∃ i j, i ≠ j ∧ wall b v i x = wall b v j x ∧
    ∀ k, wall b v i x ≤ wall b v k x}

open Classical

def triangulates (T : Finset (Finset Point)) (M : Set Point) : Prop :=
  (∀ s ∈ T, ∀ t ⊆ s, t ∈ T) ∧
  (∀ s ∈ T, AffineIndependent ℝ (fun a : ↥s ↦ (a : Point))) ∧
  (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (↑s : Set Point) ∩ convexHull ℝ (↑t : Set Point) =
    convexHull ℝ (↑(s ∩ t) : Set Point)) ∧
  (⋃ s ∈ T, convexHull ℝ (↑s : Set Point)) = M

def elementaryCollapse (T U : Finset (Finset Point)) : Prop :=
  ∃ face facet : Finset Point,
    face.Nonempty ∧ face ∈ T ∧ facet ∈ T ∧ face ⊂ facet ∧
    face.card + 1 = facet.card ∧ (∀ cell ∈ T, face ⊂ cell → cell = facet) ∧
    U = (T.erase face).erase facet

def collapsible (T : Finset (Finset Point)) : Prop :=
  ∃ p : Point, Relation.ReflTransGen elementaryCollapse T {∅, {p}}

theorem main :
    ∀ (m : ℕ) (b : Fin m → ℝ) (v : Fin m → Point),
    (∀ i, ‖v i‖ ^ 2 - (b i) ^ 2 = 1) →
    IsCompact (polyhedron b v) → (interior (polyhedron b v)).Nonempty →
    (∀ x ∈ polyhedron b v, ‖x‖ < 1) →
    (∀ i, ∃ x ∈ polyhedron b v, wall b v i x = 0 ∧
      ∀ j, j ≠ i → 0 < wall b v j x) →
    ∃ T : Finset (Finset Point), triangulates T (medialComplex b v) ∧ collapsible T := by
  sorry

end

end OMA.S_mo_10031
