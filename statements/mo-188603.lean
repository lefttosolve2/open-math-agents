import Mathlib

/-!
# MathOverflow 188603: Are there Zoll pancakes?

A Zoll surface of revolution embedded in Euclidean three-space `ℝ³` is a smoothly embedded
surface of revolution diffeomorphic to `S²` whose geodesics are all simple closed curves of the
same length `2π`. Normalizing the surface area to `4π` and geodesic period to `2π`, we ask how
flat (in pancake style) such an embedded surface can be, measured by (1) the Euclidean distance
between the two poles or (2) the Hausdorff distance to the flat unit disk `D² × {0}`.

The theorem states that there are arbitrarily flat Zoll pancakes: for every `ε > 0`, there
exists a `C^∞` embedded Zoll surface of revolution of area `4π` and geodesic length `2π` whose
inter-pole distance and Hausdorff distance to the flat unit disk are both strictly less than `ε`.
-/

namespace OMA.S_mo_188603

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mkR3 (x y z : ℝ) : R3 :=
  WithLp.toLp 2 ![x, y, z]

noncomputable def rotZ (θ : ℝ) (p : R3) : R3 :=
  mkR3 (Real.cos θ * p 0 - Real.sin θ * p 1)
    (Real.sin θ * p 0 + Real.cos θ * p 1) (p 2)

noncomputable def cross3 (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

noncomputable def sph (r θ : ℝ) : R3 :=
  mkR3 (Real.sin r * Real.cos θ) (Real.sin r * Real.sin θ) (Real.cos r)

def unitSphere : Set R3 := {p | ‖p‖ = 1}

def flatUnitDisk : Set R3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ p 2 = 0}

noncomputable def northPole : R3 := mkR3 0 0 1

noncomputable def southPole : R3 := mkR3 0 0 (-1)

def tangentSpaceAt (Ψ : R3 → R3) (p : R3) : Set R3 :=
  {v | ∃ u : R3, inner ℝ p u = 0 ∧ fderiv ℝ Ψ p u = v}

def IsSmoothRevEmbedding (Ψ : R3 → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
    (∀ θ p, Ψ (rotZ θ p) = rotZ θ (Ψ p)) ∧
    Set.InjOn Ψ unitSphere ∧
    (∀ p ∈ unitSphere, ∀ u : R3, inner ℝ p u = 0 → fderiv ℝ Ψ p u = 0 → u = 0)

noncomputable def surfaceArea (Ψ : R3 → R3) : ℝ :=
  ∫ r in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖cross3 (deriv (fun r' => Ψ (sph r' θ)) r) (deriv (fun θ' => Ψ (sph r θ')) θ)‖

def IsUnitSpeedGeodesic (Ψ : R3 → R3) (γ : ℝ → R3) : Prop :=
  ContDiff ℝ 2 γ ∧
    (∀ s, γ s ∈ Ψ '' unitSphere) ∧
    (∀ s, ‖deriv γ s‖ = 1) ∧
    (∀ s, ∀ p ∈ unitSphere, Ψ p = γ s →
      ∀ v ∈ tangentSpaceAt Ψ p, inner ℝ (deriv (deriv γ) s) v = 0)

def IsZollSurface (Ψ : R3 → R3) : Prop :=
  (∀ p ∈ unitSphere, ∀ v ∈ tangentSpaceAt Ψ p, ‖v‖ = 1 →
    ∃ γ, IsUnitSpeedGeodesic Ψ γ ∧ γ 0 = Ψ p ∧ deriv γ 0 = v) ∧
  (∀ γ, IsUnitSpeedGeodesic Ψ γ →
    (∀ s, γ (s + 2 * Real.pi) = γ s) ∧
    (∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → s₂ < 2 * Real.pi → γ s₁ ≠ γ s₂))


theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ Ψ : R3 → R3,
        IsSmoothRevEmbedding Ψ ∧
        surfaceArea Ψ = 4 * Real.pi ∧
        IsZollSurface Ψ ∧
        dist (Ψ northPole) (Ψ southPole) < ε ∧
        Metric.hausdorffDist (Ψ '' unitSphere) flatUnitDisk < ε := by
  sorry

end OMA.S_mo_188603
