import Mathlib

/-!
# MathOverflow 464220 — Splitting of normal bundle exact sequence and holomorphic retract

Let `X` be a compact complex manifold and `Y ⊂ X` a complex submanifold.
Consider the two conditions:
1. The exact sequence `0 → TY → TX|_Y → N_Y → 0` splits as an exact sequence of holomorphic
   vector bundles on `Y` (equivalently, there is a holomorphic vector bundle morphism
   `p : TX|_Y → TY` over `id_Y` with `p ∘ dι = id_{TY}`).
2. There is an open neighborhood `U` of `Y` in `X` and a holomorphic retraction `r : U → Y`
   with `r|_Y = id_Y`.

Does (1) imply (2)?
-/

namespace OMA.S_mo_464220

open Manifold ContDiff

/-- The exact sequence `0 → TY → TX|_Y → N_Y → 0` splits as an exact sequence of holomorphic
vector bundles on `Y`: there exists a holomorphic vector bundle morphism `p : ι*(TX) → TY`
over `id_Y` that is a left inverse to `dι : TY → ι*(TX)`. -/
def NormalBundleSeqSplits (n m : ℕ) {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
    (ι : Y → X) : Prop :=
  ∃ p : (y : Y) → TangentSpace 𝓘(ℂ, Fin n → ℂ) (ι y) →L[ℂ] TangentSpace 𝓘(ℂ, Fin m → ℂ) y,
    (∀ y : Y, p y ∘L mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ι y =
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin m → ℂ) y)) ∧
    (∀ y₀ : Y, ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) ω
      (inTangentCoordinates 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ι id p y₀) y₀)

/-- There exists an open neighborhood `U` of `Y` in `X` admitting a holomorphic retraction
`r : U → Y` onto `Y`. -/
def HasHolomorphicNeighborhoodRetract (n m : ℕ) {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
    (ι : Y → X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Set.range ι ⊆ U ∧
    ∃ r : X → Y, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) r U ∧
      ∀ y : Y, r (ι y) = y

/-- Does holomorphic splitting of the normal bundle exact sequence `0 → TY → TX|_Y → N_Y → 0`
imply the existence of a holomorphic neighborhood retraction `r : U → Y` for every compact
complex manifold `X` and complex submanifold `Y ⊂ X`? -/
theorem main :
    ∀ (n m : ℕ) (X Y : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
      [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
      [ConnectedSpace Y] [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
      (ι : Y → X),
      Topology.IsClosedEmbedding ι →
      ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω ι →
      (∀ y : Y, Function.Injective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ι y)) →
      NormalBundleSeqSplits n m ι →
      HasHolomorphicNeighborhoodRetract n m ι := by
  sorry

end OMA.S_mo_464220
