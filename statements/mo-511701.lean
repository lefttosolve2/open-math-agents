import Mathlib

/-!
# Pointwise hinge comparison implies local Alexandrov CBB

Source: https://mathoverflow.net/questions/511701

Does pointwise hinge comparison (for every hinge at every point, the comparison
angle is bounded above by the Alexandrov angle for sufficiently small parameters
depending on the hinge) imply uniform hinge comparison on small neighborhoods
(local Alexandrov curvature bounded below)?
-/

namespace OMA.S_mo_511701

/-- A unit-speed minimizing geodesic on `[0, L]` with `L > 0`. -/
def IsUnitSpeedGeodesic {X : Type*} [MetricSpace X] (γ : ℝ → X) (L : ℝ) : Prop :=
  0 < L ∧ ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (γ s) (γ t) = |s - t|

/-- A metric space is a length space if every pair of points is joined by a
continuous path whose finite-partition variation is arbitrarily close to their distance. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε > 0, ∃ γ : Path x y,
    ∀ (n : ℕ) (t : Fin (n + 1) → unitInterval),
      t 0 = 0 → t ⟨n, Nat.lt_succ_self n⟩ = 1 → Monotone t →
      ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ)) < dist x y + ε

/-- The comparison angle at vertex opposite side `c` in a model surface of constant
curvature `κ`, for a triangle with adjacent sides `a, b` and opposite side `c`. -/
noncomputable def comparisonAngle (κ a b c : ℝ) : ℝ :=
  if κ = 0 then
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))
  else if 0 < κ then
    Real.arccos
      ((Real.cos (Real.sqrt κ * c) -
          Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * b)) /
        (Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * b)))
  else
    Real.arccos
      ((Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
          Real.cosh (Real.sqrt (-κ) * c)) /
        (Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b)))

/-- The Alexandrov angle `θ` between two geodesics `γ₁, γ₂` starting at `p`. -/
def HasAlexandrovAngle {X : Type*} [MetricSpace X] (_p : X) (γ₁ γ₂ : ℝ → X) (θ : ℝ) : Prop :=
  Filter.Tendsto
    (fun st : ℝ × ℝ => comparisonAngle 0 st.1 st.2 (dist (γ₁ st.1) (γ₂ st.2)))
    (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0))
    (nhds θ)

/-- Pointwise hinge comparison implies local uniform hinge comparison (local CBB). -/
theorem main :
    ∀ (κ : ℝ) (X : Type) [MetricSpace X] [LocallyCompactSpace X],
      IsLengthSpace X →
      (∀ p (γ₁ γ₂ : ℝ → X) L₁ L₂,
        IsUnitSpeedGeodesic γ₁ L₁ → IsUnitSpeedGeodesic γ₂ L₂ →
        γ₁ 0 = p → γ₂ 0 = p → ∃ θ, HasAlexandrovAngle p γ₁ γ₂ θ) →
      (∀ p (γ₁ γ₂ : ℝ → X) L₁ L₂ θ,
        IsUnitSpeedGeodesic γ₁ L₁ → IsUnitSpeedGeodesic γ₂ L₂ →
        γ₁ 0 = p → γ₂ 0 = p → HasAlexandrovAngle p γ₁ γ₂ θ →
        ∃ ε₀ > 0, ∀ s ∈ Set.Ioo 0 (min ε₀ L₁), ∀ t ∈ Set.Ioo 0 (min ε₀ L₂),
          (0 < κ → s + t < Real.pi / Real.sqrt κ) →
          comparisonAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ) →
      ∀ x₀ : X, ∃ r > 0, ∃ ε > 0, ∀ p ∈ Metric.ball x₀ r,
        ∀ (γ₁ γ₂ : ℝ → X) L₁ L₂ θ,
          IsUnitSpeedGeodesic γ₁ L₁ → IsUnitSpeedGeodesic γ₂ L₂ →
          γ₁ 0 = p → γ₂ 0 = p → HasAlexandrovAngle p γ₁ γ₂ θ →
          ∀ s ∈ Set.Ioo 0 (min ε L₁), ∀ t ∈ Set.Ioo 0 (min ε L₂),
            (0 < κ → s + t < Real.pi / Real.sqrt κ) →
            comparisonAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ := by
  sorry

end OMA.S_mo_511701
