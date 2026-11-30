import Mathlib

/-!
# Which polytopes have compact realization spaces?

Source: https://mathoverflow.net/questions/482644
-/

namespace OMA.S_mo_482644

abbrev Point (d : ℕ) := Fin d → ℝ

/-- Each listed point is a vertex of the convex hull of the list. -/
def IsVertexList {d n : ℕ} (v : Fin n → Point d) : Prop :=
  ∀ i, v i ∉ convexHull ℝ (v '' ({i}ᶜ : Set (Fin n)))

/-- A face is represented by the set of vertex indices tight for a supporting inequality.
The zero functional allows both the empty face and the whole polytope. -/
def IsFace {d n : ℕ} (v : Fin n → Point d) (s : Set (Fin n)) : Prop :=
  ∃ (ℓ : Point d →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ i, ℓ (v i) ≤ b) ∧ ∀ i, i ∈ s ↔ ℓ (v i) = b

/-- A vertex permutation matches the face lattices, whose order is inclusion. -/
def SameFaceLattice {d n : ℕ} (v w : Fin n → Point d) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ s : Set (Fin n), IsFace v s ↔ IsFace w (σ '' s)

abbrev Realization {d n : ℕ} (v : Fin n → Point d) :=
  {w : Fin n → Point d // IsVertexList w ∧ SameFaceLattice v w}

/-- Homogeneous coordinates place the affine chart at first coordinate one.
Positive factors ensure that the projectivity is defined on the entire convex hull.
The permutation gives the quotient for polytopes with unlabeled vertices. -/
def ProjectivelyEquivalent {d n : ℕ} (v w : Fin n → Point d) : Prop :=
  ∃ (A : (ℝ × Point d) ≃ₗ[ℝ] (ℝ × Point d)) (σ : Equiv.Perm (Fin n)),
    ∀ i, ∃ t : ℝ, 0 < t ∧ A (1, v i) = t • ((1 : ℝ), w (σ i))

def ReducedRealizationSpace {d n : ℕ} (v : Fin n → Point d) :=
  Quot (fun w z : Realization v => ProjectivelyEquivalent w.1 z.1)

/-- The quotient topology comes from the subspace topology on the vertex configurations. -/
instance {d n : ℕ} (v : Fin n → Point d) : TopologicalSpace (ReducedRealizationSpace v) :=
  TopologicalSpace.coinduced
    (Quot.mk (fun w z : Realization v => ProjectivelyEquivalent w.1 z.1)) inferInstance

theorem main :
    ∃ (d n : ℕ) (v : Fin n → Point d),
      0 < n ∧ IsVertexList v ∧ CompactSpace (ReducedRealizationSpace v) ∧
        ¬ DiscreteTopology (ReducedRealizationSpace v) := by
  sorry

end OMA.S_mo_482644
