import Mathlib

/-!
# Weak periodic solvability for a linear Neumann heat equation

Bogdan, Periodic solution for linear parabolic equation, existence and regularity.
https://mathoverflow.net/questions/433454

The existence premise of the second question is expressed in the periodic weak
formulation. Periodic smooth tests are unrestricted at the spatial boundary in
the equation, encoding homogeneous Neumann data. Tests supported inside the
domain identify the square-integrable weak spatial gradient.
-/

namespace OMA.S_mo_433454

open Set MeasureTheory
open scoped ContDiff

def SmoothDomain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ r > (0 : ℝ), ∃ ρ : E → ℝ,
      ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
        ∀ y ∈ Metric.ball x r, y ∈ Ω ↔ ρ y < 0

def TimePeriodic {E F : Type} (T : ℝ) (u : ℝ × E → F) : Prop :=
  ∀ x, Function.Periodic (fun t => u (t, x)) T

noncomputable def cylinder {E : Type} [MeasurableSpace E]
    (μ : Measure E) (T : ℝ) (Ω : Set E) : Measure (ℝ × E) :=
  ((volume : Measure ℝ).prod μ).restrict (Ioo 0 T ×ˢ Ω)

def WeakSolution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (T : ℝ) (Ω : Set E)
    (c f u : ℝ × E → ℝ) (q : ℝ × E → E) : Prop :=
  TimePeriodic T u ∧ TimePeriodic T q ∧
  MemLp u 2 (cylinder μ T Ω) ∧ MemLp q 2 (cylinder μ T Ω) ∧
  (∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → TimePeriodic T φ →
    (∀ t, tsupport (fun x => φ (t, x)) ⊆ Ω) →
    ∀ v : E, ∫ p, u p * fderiv ℝ φ p (0, v) ∂cylinder μ T Ω =
      ∫ p, -(φ p * inner ℝ (q p) v) ∂cylinder μ T Ω) ∧
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → TimePeriodic T φ →
    ∫ p, (-u p * fderiv ℝ φ p (1, 0) + fderiv ℝ φ p (0, q p) + c p * u p * φ p)
      ∂cylinder μ T Ω = ∫ p, f p * φ p ∂cylinder μ T Ω

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) (T : ℝ)
    (c f : ℝ × E → ℝ), SmoothDomain Ω → 0 < T →
    TimePeriodic T c → TimePeriodic T f →
    MemLp c ⊤ (cylinder μ T Ω) → MemLp f 2 (cylinder μ T Ω) →
    ∃ u q, WeakSolution μ T Ω c f u q := by
  sorry

end OMA.S_mo_433454
