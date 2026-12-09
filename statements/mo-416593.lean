import Mathlib

/-!
# Homology of stratified smooth fiber bundles

Source: https://mathoverflow.net/questions/416593

Let `f : X → Y` be a smooth map between connected smooth manifolds. Suppose `Y` is a finite
disjoint union of locally closed smooth submanifolds `Y_i` (`i = 1, ..., k`) such that each
restriction `f⁻¹(Y_i) → Y_i` is a smooth fiber bundle inducing an isomorphism on integral
singular homology `H_*(f⁻¹(Y_i); ℤ) → H_*(Y_i; ℤ)`. Does it follow that
`f_* : H_*(X; ℤ) → H_*(Y; ℤ)` is an isomorphism?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_416593

/-- A continuous map `g : A → B` induces an isomorphism on integral singular homology in every
degree `d : ℕ`. -/
noncomputable def IsIntegralHomologyIso {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (g : A → B) (hg : Continuous g) : Prop :=
  ∀ d : ℕ, CategoryTheory.IsIso
    (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} d).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨g, hg⟩))

/-- A continuous map `p : E → B` between smooth manifolds is a smooth fiber bundle if there is a
smooth manifold fiber `F` such that every point of `B` has an open neighborhood `U` over which
`p⁻¹(U)` is smoothly diffeomorphic to `U × F` compatibly with `p`. -/
def IsSmoothFiberBundle (e b : ℕ) {E B : Type}
    [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin e)) E]
    [IsManifold (𝓡 e) (⊤ : ℕ∞) E]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin b)) B]
    [IsManifold (𝓡 b) (⊤ : ℕ∞) B]
    (p : E → B) (hp : Continuous p) : Prop :=
  ∃ (d : ℕ) (F : Type) (_ : TopologicalSpace F) (_ : T2Space F)
    (_ : SecondCountableTopology F)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) F)
    (_ : IsManifold (𝓡 d) (⊤ : ℕ∞) F),
    ∀ y : B, ∃ (U : TopologicalSpace.Opens B), y ∈ U ∧
      ∃ φ : Diffeomorph (𝓡 e) ((𝓡 b).prod (𝓡 d))
        (⟨p ⁻¹' (U : Set B), U.isOpen.preimage hp⟩ : TopologicalSpace.Opens E)
        (U × F) (⊤ : ℕ∞),
        ∀ x, (φ x).1.1 = p x.1

/-- MathOverflow 416593: whether a smooth map between connected smooth manifolds whose
restrictions over a finite stratification of `Y` into disjoint locally closed submanifolds are
smooth fiber bundles inducing isomorphisms on integral singular homology must itself induce an
isomorphism on integral singular homology. -/
theorem main :
    ∀ (m n : ℕ) (X Y : Type)
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) (⊤ : ℕ∞) X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) (⊤ : ℕ∞) Y]
      (f : X → Y) (hf : ContMDiff (𝓡 m) (𝓡 n) (⊤ : ℕ∞) f)
      (k : ℕ) (strata : Fin k → Set Y),
      Pairwise (Function.onFun Disjoint strata) →
      (⋃ i, strata i) = Set.univ →
      (∀ i, IsLocallyClosed (strata i)) →
      (∀ i, ∃ (dY : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin dY)) (strata i))
        (_ : IsManifold (𝓡 dY) (⊤ : ℕ∞) (strata i))
        (dX : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin dX)) (f ⁻¹' strata i))
        (_ : IsManifold (𝓡 dX) (⊤ : ℕ∞) (f ⁻¹' strata i)),
        Manifold.IsSmoothEmbedding (𝓡 dY) (𝓡 n) (⊤ : ℕ∞)
          (Subtype.val : strata i → Y) ∧
        Manifold.IsSmoothEmbedding (𝓡 dX) (𝓡 m) (⊤ : ℕ∞)
          (Subtype.val : f ⁻¹' strata i → X) ∧
        IsSmoothFiberBundle dX dY
          (Set.MapsTo.restrict f (f ⁻¹' strata i) (strata i)
            (Set.mapsTo_preimage f (strata i)))
          (hf.continuous.restrict (Set.mapsTo_preimage f (strata i))) ∧
        IsIntegralHomologyIso
          (Set.MapsTo.restrict f (f ⁻¹' strata i) (strata i)
            (Set.mapsTo_preimage f (strata i)))
          (hf.continuous.restrict (Set.mapsTo_preimage f (strata i)))) →
      IsIntegralHomologyIso f hf.continuous := by
  sorry

end OMA.S_mo_416593
