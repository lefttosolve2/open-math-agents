import Mathlib

/-!
# Boundary Cauchy uniqueness for the heat equation on the full space-time cylinder

Source: https://mathoverflow.net/questions/424326

Asks whether, for a bounded Lipschitz domain `Ω ⊆ ℝ^n` with a `C^2` boundary submanifold
`γ ⊆ ∂Ω`, every classical solution `u : Ω × [0, T] → ℝ` of the heat equation `u_t - Δ u = 0`
that is continuous up to the boundary and satisfies `u = 0` and `∂_ν u = 0` on the lateral
surface `Σ := γ × [T₀, T₁]` (for a time subinterval `[T₀, T₁] ⊂ (0, T)`) must vanish
identically on the whole space-time cylinder `Ω × [0, T]`.
-/

namespace OMA.S_mo_424326

/-- Euclidean `n`-space `ℝ^n`. -/
abbrev Euclid (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A nonempty connected bounded open set `Ω ⊆ ℝ^n` whose boundary `∂Ω` is locally the graph of
a Lipschitz function over a hyperplane, with `Ω` lying on one side of the graph. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (Euclid n)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (r : ℝ) (K : NNReal) (w : Euclid n) (φ : Euclid n → ℝ),
    0 < r ∧ ‖w‖ = 1 ∧ LipschitzWith K φ ∧ φ 0 = 0 ∧
    (∀ (y : Euclid n) (s : ℝ), φ (y + s • w) = φ y) ∧
    Ω ∩ Metric.ball p r = {x ∈ Metric.ball p r | inner ℝ (x - p) w < φ (x - p)} ∧
    frontier Ω ∩ Metric.ball p r = {x ∈ Metric.ball p r | inner ℝ (x - p) w = φ (x - p)}

/-- A nonempty relatively open `C^2` hypersurface `γ ⊆ ∂Ω` equipped with its outward unit normal
vector field `ν` along `γ`. -/
def IsC2BoundarySubmanifold {n : ℕ} (Ω γ : Set (Euclid n)) (ν : Euclid n → Euclid n) : Prop :=
  γ ⊆ frontier Ω ∧ γ.Nonempty ∧
  (∃ U : Set (Euclid n), IsOpen U ∧ γ = U ∩ frontier Ω) ∧
  ∀ p ∈ γ, ‖ν p‖ = 1 ∧ ∃ (r : ℝ) (w : Euclid n) (φ : Euclid n → ℝ),
    0 < r ∧ ‖w‖ = 1 ∧ ContDiffOn ℝ 2 φ (Metric.ball 0 r) ∧ φ 0 = 0 ∧
    (∀ (y : Euclid n) (s : ℝ), φ (y + s • w) = φ y) ∧
    Ω ∩ Metric.ball p r = {x ∈ Metric.ball p r | inner ℝ (x - p) w < φ (x - p)} ∧
    frontier Ω ∩ Metric.ball p r = {x ∈ Metric.ball p r | inner ℝ (x - p) w = φ (x - p)} ∧
    (∀ v : Euclid n, inner ℝ v w = (fderiv ℝ φ 0) v → inner ℝ (ν p) v = 0) ∧
    0 < inner ℝ (ν p) w

/-- Spatial Laplacian `Δ f(x) = ∑_{i=1}^n ∂²f/∂x_i²(x)` on `ℝ^n`. -/
noncomputable def spatialLaplacian {n : ℕ} (f : Euclid n → ℝ) (x : Euclid n) : ℝ :=
  ∑ i : Fin n, iteratedDeriv 2 (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- `u : ℝ^n → ℝ → ℝ` is a classical solution of the heat equation `u_t - Δ u = 0` on
`Ω × [0, T]` that is continuous up to the boundary `closure Ω × [0, T]`. -/
def IsClassicalHeatSolution {n : ℕ} (Ω : Set (Euclid n)) (T : ℝ)
    (u : Euclid n → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : Euclid n × ℝ => u q.1 q.2) (closure Ω ×ˢ Set.Icc 0 T) ∧
  ContDiffOn ℝ 2 (fun q : Euclid n × ℝ => u q.1 q.2) (Ω ×ˢ Set.Ioo 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x => u x t) Ω) ∧
  (∀ x ∈ Ω, ContDiffOn ℝ 1 (fun t => u x t) (Set.Icc 0 T)) ∧
  (∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun s => u x s) (Set.Icc 0 T) t - spatialLaplacian (fun y => u y t) x = 0)

/-- Vanishing Cauchy data `u = 0` and outward normal derivative `∂_ν u = 0` on the lateral
boundary `Σ := γ × [T₀, T₁]`. -/
def HasZeroLateralCauchyData {n : ℕ} (γ : Set (Euclid n)) (ν : Euclid n → Euclid n)
    (T₀ T₁ : ℝ) (u : Euclid n → ℝ → ℝ) : Prop :=
  ∀ p ∈ γ, ∀ t ∈ Set.Icc T₀ T₁,
    u p t = 0 ∧ HasDerivWithinAt (fun s : ℝ => u (p + s • ν p) t) 0 (Set.Iic 0) 0

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Ω γ : Set (Euclid n)) (ν : Euclid n → Euclid n),
      IsBoundedLipschitzDomain Ω →
      IsC2BoundarySubmanifold Ω γ ν →
    ∀ (T T₀ T₁ : ℝ), 0 < T₀ → T₀ < T₁ → T₁ < T →
    ∀ (u : Euclid n → ℝ → ℝ),
      IsClassicalHeatSolution Ω T u →
      HasZeroLateralCauchyData γ ν T₀ T₁ u →
    ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, u x t = 0 := by
  sorry

end OMA.S_mo_424326
