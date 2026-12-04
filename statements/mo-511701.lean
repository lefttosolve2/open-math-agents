import Mathlib

/-!
# Pointwise hinge comparison implies local Alexandrov CBB

Source: https://mathoverflow.net/questions/511701
Credit: @bufoproover

Let `X` be a locally compact length space, and fix a real curvature parameter `κ`.
The length-space convention is that the distance between two points is the infimum
of the lengths of continuous paths joining them, with length given by metric total
variation. No completeness assumption is imposed.

A hinge at `p` consists of two unit-speed minimizing geodesic segments
`γ₁ : [0, L₁] → X` and `γ₂ : [0, L₂] → X`, with `L₁, L₂ > 0` and
`γ₁(0) = γ₂(0) = p`. The functions in the formalization are used only on these
intervals. The hinge angle is assumed to exist and is the joint limit of the
Euclidean comparison angles as both truncation times tend to zero independently
through positive values in the respective domains.

Suppose that for every hinge at every `p` there is a radius `ε > 0`, allowed to
depend on `p`, `γ₁`, and `γ₂`, such that the hinge angle is at least the
curvature-`κ` comparison angle at `p` for `p, γ₁(s), γ₂(t)`, whenever
`0 < s ≤ L₁`, `0 < t ≤ L₂`, `s < ε`, and `t < ε`. Zero truncation times
are excluded because the comparison angle then has a zero adjacent side.
For `κ > 0` the comparison is made for triangles of perimeter strictly below
`2π / √κ`. Degenerate triangles with positive adjacent sides are included
when the comparison angle is defined.

Must `X` be locally CBB at curvature `κ`? The conclusion is stated in the
source's local uniformity formulation: every point has a compact neighborhood
on which a single positive `ε` works for every hinge with both sides contained
in that neighborhood. The statement asserts the affirmative answer.
-/

namespace OMA.S_mo_511701

def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, edist x y =
    ⨅ γ : Path x y, eVariationOn (fun t : ℝ => γ.extend t) (Set.Icc 0 1)

noncomputable def comparisonAngle (κ a b c : ℝ) : ℝ :=
  Real.arccos
    (if 0 < κ then
      let k := Real.sqrt κ
      (Real.cos (k * c) - Real.cos (k * a) * Real.cos (k * b)) /
        (Real.sin (k * a) * Real.sin (k * b))
    else if κ < 0 then
      let k := Real.sqrt (-κ)
      (Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * c)) /
        (Real.sinh (k * a) * Real.sinh (k * b))
    else
      (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

variable {X : Type*} [MetricSpace X]

def IsHingeSide (p : X) (L : ℝ) (γ : ℝ → X) : Prop :=
  0 < L ∧ γ 0 = p ∧ Isometry (fun t : Set.Icc (0 : ℝ) L => γ t.val)

def IsHingeAngle (L₁ L₂ : ℝ) (γ₁ γ₂ : ℝ → X) (θ : ℝ) : Prop :=
  Filter.Tendsto
    (fun st : ℝ × ℝ =>
      comparisonAngle 0 st.1 st.2 (dist (γ₁ st.1) (γ₂ st.2)))
    (nhdsWithin ((0 : ℝ), (0 : ℝ)) (Set.prod (Set.Ioc 0 L₁) (Set.Ioc 0 L₂)))
    (nhds θ)

def HingeComparisonAtScale (κ ε L₁ L₂ : ℝ) (γ₁ γ₂ : ℝ → X) : Prop :=
  ∃ θ : ℝ, IsHingeAngle L₁ L₂ γ₁ γ₂ θ ∧
    ∀ s ∈ Set.Ioc 0 L₁, ∀ t ∈ Set.Ioc 0 L₂,
      s < ε → t < ε →
      let c := dist (γ₁ s) (γ₂ t)
      (κ ≤ 0 ∨ s + t + c < 2 * Real.pi / Real.sqrt κ) →
        comparisonAngle κ s t c ≤ θ

def PointwiseHingeComparison (κ : ℝ) : Prop :=
  ∀ (p : X) (L₁ L₂ : ℝ) (γ₁ γ₂ : ℝ → X),
    IsHingeSide p L₁ γ₁ → IsHingeSide p L₂ γ₂ →
      ∃ ε > 0, HingeComparisonAtScale κ ε L₁ L₂ γ₁ γ₂

def LocallyCBB (κ : ℝ) : Prop :=
  ∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ nhds x ∧
    ∃ ε > 0, ∀ p ∈ K, ∀ (L₁ L₂ : ℝ) (γ₁ γ₂ : ℝ → X),
      IsHingeSide p L₁ γ₁ → IsHingeSide p L₂ γ₂ →
      Set.MapsTo γ₁ (Set.Icc 0 L₁) K → Set.MapsTo γ₂ (Set.Icc 0 L₂) K →
        HingeComparisonAtScale κ ε L₁ L₂ γ₁ γ₂

theorem main :
    ∀ (X : Type*) [MetricSpace X] [LocallyCompactSpace X] (κ : ℝ),
      IsLengthSpace X → PointwiseHingeComparison (X := X) κ → LocallyCBB (X := X) κ := by
  sorry

end OMA.S_mo_511701
