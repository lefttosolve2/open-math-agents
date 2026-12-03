import Mathlib

namespace OMA.S_mo_127956

open scoped LinearAlgebra.Projectivization

def IsStronglyContinuous {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : (H ≃ₗᵢ[ℂ] H) →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  letI : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
    ⨅ x : H, TopologicalSpace.induced (fun u => u x) inferInstance
  ∀ v : V, Continuous (fun u : H ≃ₗᵢ[ℂ] H => ρ u v)

def IsIrreducibleRep {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : (H ≃ₗᵢ[ℂ] H) →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
    (∀ u : H ≃ₗᵢ[ℂ] H, ∀ w ∈ W, ρ u w ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [CompleteSpace V] [TopologicalSpace.SeparableSpace V] [Nontrivial V],
      ¬ FiniteDimensional ℂ H →
      ∀ (ρ : (H ≃ₗᵢ[ℂ] H) →* (V ≃ₗᵢ[ℂ] V)),
        IsStronglyContinuous ρ →
        IsIrreducibleRep ρ →
        ∀ (v : V) (hv : v ≠ 0),
          @IsClosed (ℙ ℂ V) (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance)
            (Set.range (fun u : H ≃ₗᵢ[ℂ] H =>
              Projectivization.mk ℂ (ρ u v) ((map_ne_zero_iff (ρ u) (ρ u).injective).mpr hv))) := by
  sorry

end OMA.S_mo_127956
