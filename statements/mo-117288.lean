import Mathlib

/-!
# Geodesics on the oriented real Grassmannian

https://mathoverflow.net/questions/117288

The answer gives the general lifting theorem for a covering local isometry,
which applies to the oriented double cover with its covering metric.
For intrinsic Riemannian distances, a parametrized geodesic of speed v is
characterized by multiplying distances on sufficiently small parameter
intervals by v. The statement uses that metric characterization.
-/

namespace OMA.S_mo_117288

open unitInterval

def GeodesicAtSpeed {M : Type*} [MetricSpace M] (v : ℝ) (γ : C(I, M)) : Prop :=
  0 ≤ v ∧ ∀ t : I, ∃ U : Set I, IsOpen U ∧ t ∈ U ∧
    ∀ s ∈ U, ∀ r ∈ U, dist (γ s) (γ r) = v * dist s r

def LocalIsometry {M N : Type*} [MetricSpace M] [MetricSpace N] (p : M → N) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ a ∈ U, ∀ b ∈ U, dist (p a) (p b) = dist a b

theorem main :
    ∀ {M N : Type} [MetricSpace M] [MetricSpace N] (p : M → N),
      IsCoveringMap p → LocalIsometry p →
      ∀ (γ : C(I, N)) (x : M), γ 0 = p x →
      ∃! η : C(I, M), (p ∘ η = γ ∧ η 0 = x) ∧
        ∀ v : ℝ, GeodesicAtSpeed v η ↔ GeodesicAtSpeed v γ := by
  sorry

end OMA.S_mo_117288
