import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Is a Difference of Fiber Bundles a Fiber Bundle?

Source: https://mathoverflow.net/questions/304217

Let `M` and `N` be smooth manifolds and let `f : M → N` be a smooth fiber bundle
(locally smoothly isomorphic to a projection from a direct product onto one factor).
Let `Z ⊆ M` be a closed embedded smooth submanifold such that `f|_Z : Z → N` is also
a smooth fiber bundle. Is `f|_{M \ Z} : M \ Z → N` necessarily a smooth fiber bundle?
-/

namespace OMA.S_mo_304217

open scoped Manifold ContDiff
open TopologicalSpace

/-- A smooth map `f : M → N` between smooth manifolds without boundary is a smooth fiber
bundle if there exists a smooth manifold `F` (the typical fiber) such that every point of `N`
has an open neighborhood `U` over which `f` is diffeomorphic to the first projection `U × F → U`. -/
def IsSmoothFiberBundle
    (EM EN : Type) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    {M N : Type} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (f : M → N) : Prop :=
  ∃ hf : CMDiff ∞ f,
    ∃ (EF : Type) (_ : NormedAddCommGroup EF) (_ : NormedSpace ℝ EF) (_ : FiniteDimensional ℝ EF)
      (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace EF F) (_ : IsManifold 𝓘(ℝ, EF) ∞ F)
      (_ : T2Space F) (_ : SecondCountableTopology F),
      ∀ y : N, ∃ U : Opens N, y ∈ U ∧
        ∃ φ : (⟨f ⁻¹' U, hf.continuous.isOpen_preimage U U.isOpen⟩ : Opens M) ≃ₘ⟮𝓘(ℝ, EM),
            𝓘(ℝ, EN).prod 𝓘(ℝ, EF)⟯ (U × F),
          ∀ x, (φ x).1.1 = f x.1

/-- Does removing a closed smooth subbundle `Z ⊆ M` from a smooth fiber bundle `f : M → N`
always yield a smooth fiber bundle `f|_{M \ Z} : M \ Z → N`? -/
theorem main :
    ∀ {EM EN EZ : Type}
      [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
      [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
      [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
      {M N : Type}
      [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
      [T2Space N] [SecondCountableTopology N]
      (f : M → N) (Z : Set M)
      (hZ_closed : IsClosed Z)
      [ChartedSpace EZ Z] [IsManifold 𝓘(ℝ, EZ) ∞ Z],
      IsSmoothFiberBundle EM EN f →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EZ) 𝓘(ℝ, EM) ∞ (Subtype.val : Z → M) →
      IsSmoothFiberBundle EZ EN (fun z : Z => f z.1) →
      IsSmoothFiberBundle EM EN
        (fun x : (⟨Zᶜ, hZ_closed.isOpen_compl⟩ : Opens M) => f x.1) := by
  sorry

end OMA.S_mo_304217
