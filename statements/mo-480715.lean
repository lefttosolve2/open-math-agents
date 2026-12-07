import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.Matrix

namespace OMA.S_mo_480715

open scoped Matrix.Norms.Elementwise

/-- A real matrix `g ∈ GL_n(ℝ)` viewed in the ambient Euclidean space `Mat_{n × n}(ℝ)`. -/
def toMatrix {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  g.1

/-- Smoothness of a kernel `ρ : G → ℝ → ℝ` on `G × (0, ∞)` for a closed matrix Lie group
`G ≤ GL_n(ℝ)`, expressed via a `C^∞` extension to `U × (0, ∞)` on an open neighborhood `U` of
`G` in `Mat_{n × n}(ℝ)`. -/
def IsSmoothOnMatrixGroup {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (ρ : G → ℝ → ℝ) : Prop :=
  ∃ (U : Set (Matrix (Fin n) (Fin n) ℝ)) (F : (Matrix (Fin n) (Fin n) ℝ × ℝ) → ℝ),
    IsOpen U ∧
    (∀ g : G, toMatrix g.1 ∈ U) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Set.Ioi 0) ∧
    ∀ (g : G) (t : ℝ), 0 < t → F (toMatrix g.1, t) = ρ g t

/-- Condition (1): conjugation invariance `ρ(g₁ g₂, t) = ρ(g₂ g₁, t)` for all `g₁, g₂ ∈ G` and
`t > 0`. -/
def IsConjugationInvariant {G : Type*} [Group G] (ρ : G → ℝ → ℝ) : Prop :=
  ∀ (g₁ g₂ : G) (t : ℝ), 0 < t → ρ (g₁ * g₂) t = ρ (g₂ * g₁) t

/-- The `2k`-fold convolution identity
`∫_G ∏_{j < k} ρ_k(g_{2j+1} h, t) ρ_k(h⁻¹ g_{2j+2}, t) dμ(h) = ρ_k(g₁ g₂ ⋯ g_{2k}, φ_k(t))`
for all `g₁, …, g_{2k} ∈ G` and all `t > 0`, with `φ_k : (0, ∞) → (0, ∞)`. -/
def SatisfiesGeneralizedSemigroup {G : Type*} [Group G] [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (k : ℕ) (ρ : G → ℝ → ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < φ t) ∧
  ∀ (g : Fin k → G × G) (t : ℝ), 0 < t →
    (∫ h : G, ∏ j : Fin k, (ρ ((g j).1 * h) t * ρ (h⁻¹ * (g j).2) t) ∂μ) =
      ρ ((List.ofFn (fun j : Fin k => (g j).1 * (g j).2)).prod) (φ t)

/-- `ρ : G → ℝ → ℝ` is spatially non-constant on `G` for at least one positive time `t > 0`. -/
def IsNonconstantKernel {G : Type*} (ρ : G → ℝ → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ g₁ g₂ : G, ρ g₁ t ≠ ρ g₂ t

/-- For every nontrivial connected compact matrix Lie group `G ≤ GL_n(ℝ)` equipped with its
normalized Haar measure `μ` and smooth conjugation-invariant convolution-semigroup heat kernel
`ρ : G × (0, ∞) → ℝ`, and for every positive integer `k ≥ 1`, do there exist a spatially
non-constant smooth function `ρ_k : G × (0, ∞) → ℝ` and a map `φ_k : (0, ∞) → (0, ∞)` (agreeing
with `ρ` and `t ↦ 2 t` when `k = 1`) satisfying conjugation invariance and the `2k`-fold
generalized convolution semigroup identity? -/
theorem main :
    ∀ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)),
      IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)) →
      CompactSpace G → ConnectedSpace G → Nontrivial G →
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G),
        μ.IsHaarMeasure → MeasureTheory.IsProbabilityMeasure μ →
        ∀ ρ : G → ℝ → ℝ,
          IsSmoothOnMatrixGroup G ρ →
          IsConjugationInvariant ρ →
          SatisfiesGeneralizedSemigroup μ 1 ρ (fun t : ℝ => 2 * t) →
          (∀ t : ℝ, 0 < t → ∃ g₁ g₂ : G, ρ g₁ t ≠ ρ g₂ t) →
          ∀ k : ℕ, 1 ≤ k →
            ∃ (ρk : G → ℝ → ℝ) (φk : ℝ → ℝ),
              IsSmoothOnMatrixGroup G ρk ∧
              IsConjugationInvariant ρk ∧
              SatisfiesGeneralizedSemigroup μ k ρk φk ∧
              IsNonconstantKernel ρk ∧
              (k = 1 → (∀ (g : G) (t : ℝ), 0 < t → ρk g t = ρ g t) ∧
                (∀ t : ℝ, 0 < t → φk t = 2 * t)) := by
  sorry

end OMA.S_mo_480715
