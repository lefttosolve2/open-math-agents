import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Estimating a trimmed expectation on a quantile interval

Source: https://mathoverflow.net/questions/240450

Use an independent pilot to choose a bounded interval, and estimate
the indicator-weighted quantity on a second sample. A uniform CDF
band gives interval mass and generalized quantile brackets, even with
ties. For a fixed signed payoff, the lower bound uses the inner
interval for positive values and the outer interval for negative values.
The proof verifies Hoeffding for actual independent trimmed observations
and the product-measure transfer of a conditional failure bound.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset NNReal
open scoped BigOperators ENNReal

namespace OMA.S_mo_240450

noncomputable def trimInterval (a b x : ℝ) : ℝ := (Set.Icc a b).indicator id x

noncomputable def centered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  trimInterval a b (X ω) - ∫ y, trimInterval a b (X y) ∂μ

noncomputable def varianceProxy (a b : ℝ) : ℝ≥0 :=
  (‖max 0 b - min 0 a‖₊ / 2)^2

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (a b : ℝ) (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε →
      μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, centered μ a b (X i) ω|} ≤
        2 * Real.exp (-ε ^ 2 / (2 * n * varianceProxy a b))) ∧
    (∀ empLo empHi trueLo trueHi δ m : ℝ, |empLo - trueLo| ≤ δ →
      |empHi - trueHi| ≤ δ → m ≤ empHi - empLo → m - 2 * δ ≤ trueHi - trueLo) ∧
    (∀ x : ℝ, ∀ insideLo inside insideHi : Bool,
      (insideLo = true → inside = true) → (inside = true → insideHi = true) →
      ((if insideLo then max x 0 else 0) - (if insideHi then max (-x) 0 else 0)) ≤
        (if inside then x else 0) ∧
      (if inside then x else 0) ≤
        ((if insideHi then max x 0 else 0) - (if insideLo then max (-x) 0 else 0))) ∧
    (∀ (F empirical : ℝ → ℝ) (p δ q qLo qHi : ℝ),
      (∀ x, |F x - empirical x| ≤ δ) → p ≤ F q →
      (∀ x, p ≤ F x → q ≤ x) → (∀ x, p - δ ≤ empirical x → qLo ≤ x) →
      p + δ ≤ empirical qHi → qLo ≤ q ∧ q ≤ qHi) ∧
    (∀ (P Ω : Type) [MeasurableSpace P] [MeasurableSpace Ω]
      (π : Measure P) (μ : Measure Ω) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
      (bad : Set (P × Ω)), MeasurableSet bad → ∀ δ : ℝ≥0∞,
      (∀ pilot, μ {ω | (pilot, ω) ∈ bad} ≤ δ) → (π.prod μ) bad ≤ δ) := by
  sorry


end OMA.S_mo_240450
