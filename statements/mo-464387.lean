import Mathlib

namespace OMA.S_mo_464387

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def halfPlane : Set E2 := {w | 0 ≤ w 1}

def IsC1SurfaceWithNormal (S : Set E3) (N : S → E3) : Prop :=
  (∀ p : S, ∃ (U : Set E2) (_ : IsOpen U) (φ : E2 → E3) (_ : ContDiffOn ℝ 1 φ U)
      (hmem : ∀ x ∈ U, φ x ∈ S),
      (∀ x ∈ U, Function.Injective (fderiv ℝ φ x)) ∧
      Topology.IsOpenEmbedding (fun x : U => (⟨φ x.1, hmem x.1 x.2⟩ : S)) ∧
      p ∈ Set.range (fun x : U => (⟨φ x.1, hmem x.1 x.2⟩ : S))) ∧
  (∀ p : S, ‖N p‖ = 1) ∧
  UniformContinuous N ∧
  (∀ (p : S) (U : Set E2) (_ : IsOpen U) (φ : E2 → E3),
      ContDiffOn ℝ 1 φ U → (hmem : ∀ x ∈ U, φ x ∈ S) →
      Topology.IsOpenEmbedding (fun x : U => (⟨φ x.1, hmem x.1 x.2⟩ : S)) →
      ∀ x ∈ U, φ x = p.1 → ∀ v : E2, inner ℝ (N p) (fderiv ℝ φ x v) = 0)

def IsC0SurfaceWithBoundary (S : Set E3) : Prop :=
  ∀ p : closure S, ∃ (U : Set E2) (_ : IsOpen U) (ψ : E2 → E3)
      (hmem : ∀ x ∈ U ∩ halfPlane, ψ x ∈ closure S),
      Topology.IsOpenEmbedding
        (fun x : ↥(U ∩ halfPlane) => (⟨ψ x.1, hmem x.1 x.2⟩ : closure S)) ∧
      (∀ x ∈ U ∩ halfPlane, ψ x ∈ S ↔ 0 < x 1) ∧
      p ∈ Set.range (fun x : ↥(U ∩ halfPlane) => (⟨ψ x.1, hmem x.1 x.2⟩ : closure S))

def IsC1Curve (C : Set E3) : Prop :=
  ∀ p : C, ∃ (I : Set ℝ) (_ : IsOpen I) (γ : ℝ → E3) (_ : ContDiffOn ℝ 1 γ I)
      (hmem : ∀ t ∈ I, γ t ∈ C),
      (∀ t ∈ I, deriv γ t ≠ 0) ∧
      Topology.IsOpenEmbedding (fun t : I => (⟨γ t.1, hmem t.1 t.2⟩ : C)) ∧
      p ∈ Set.range (fun t : I => (⟨γ t.1, hmem t.1 t.2⟩ : C))

def IsC1ManifoldWithBoundary (S : Set E3) : Prop :=
  ∀ p : closure S, ∃ (U : Set E2) (_ : IsOpen U) (ψ : E2 → E3)
      (_ : ContDiffOn ℝ 1 ψ (U ∩ halfPlane))
      (hmem : ∀ x ∈ U ∩ halfPlane, ψ x ∈ closure S),
      (∀ x ∈ U ∩ halfPlane, Function.Injective (fderivWithin ℝ ψ (U ∩ halfPlane) x)) ∧
      Topology.IsOpenEmbedding
        (fun x : ↥(U ∩ halfPlane) => (⟨ψ x.1, hmem x.1 x.2⟩ : closure S)) ∧
      (∀ x ∈ U ∩ halfPlane, ψ x ∈ S ↔ 0 < x 1) ∧
      p ∈ Set.range (fun x : ↥(U ∩ halfPlane) => (⟨ψ x.1, hmem x.1 x.2⟩ : closure S))

theorem main :
    ∀ (S : Set E3) (N : S → E3),
      S.Nonempty →
      (closure S \ S).Nonempty →
      IsC1SurfaceWithNormal S N →
      IsC0SurfaceWithBoundary S →
      IsC1Curve (closure S \ S) →
      IsC1ManifoldWithBoundary S := by
  sorry

end OMA.S_mo_464387
