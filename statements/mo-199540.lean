import Mathlib

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_199540

/-- Invariance of a probability measure under every transition kernel. -/
def Stationary (P : ℝ≥0 → ℝ → Measure ℝ) (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧
    ∀ t : ℝ≥0, ∀ A : Set ℝ, MeasurableSet A →
      (∫⁻ x, P t x A ∂ρ) = ρ A

/-- Ergodicity of an invariant probability measure, expressed by extremality
among invariant probability measures. -/
def Ergodic (P : ℝ≥0 → ℝ → Measure ℝ) (ρ : Measure ℝ) : Prop :=
  Stationary P ρ ∧
    ∀ (μ ν : Measure ℝ) (a : ℝ≥0), 0 < a → a < 1 →
      Stationary P μ → Stationary P ν →
      ρ = (a : ℝ≥0∞) • μ + ((1 - a : ℝ≥0) : ℝ≥0∞) • ν → μ = ρ ∧ ν = ρ

/-- Does joint measurability of the process suffice for the occupation averages
to converge almost surely to its ergodic initial law?
Source: https://mathoverflow.net/questions/199540 -/
theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (P : ℝ≥0 → ℝ → Measure ℝ) (ρ : Measure ℝ)
    (hprob : ∀ t x, IsProbabilityMeasure (P t x))
    (hkernel : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun tx : ℝ≥0 × ℝ => P tx.1 tx.2 A))
    (hzero : ∀ x, P 0 x = Measure.dirac x)
    (hcompose : ∀ s t x, ∀ A : Set ℝ, MeasurableSet A →
      P (s + t) x A = ∫⁻ y, P t y A ∂(P s x))
    (hρ : Ergodic P ρ) (hinitial : Measure.map (X 0) ℙ = ρ)
    (hadapted : ∀ t, Measurable[F t] (X t))
    (hjoint : Measurable (fun tw : ℝ≥0 × Ω => X tw.1 tw.2))
    (hMarkov : ∀ s t, ∀ A : Set ℝ, MeasurableSet A →
      ∀ B : Set Ω, MeasurableSet[F s] B →
        ℙ (B ∩ X (s + t) ⁻¹' A) = ∫⁻ ω in B, P t (X s ω) A ∂ℙ),
    ∀ A : Set ℝ, MeasurableSet A → ∀ᵐ ω ∂ℙ,
      Tendsto (fun T : ℝ≥0 =>
        (T : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) (T : ℝ),
          A.indicator (fun _ => (1 : ℝ)) (X t.toNNReal ω)) atTop (𝓝 (ρ A).toReal) := by
  sorry

end OMA.S_mo_199540
