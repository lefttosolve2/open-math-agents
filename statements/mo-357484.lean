import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Relative mean concentration of a subgaussian vector without independence

MathOverflow question 357484, condition (1b) in the dependent case.
https://mathoverflow.net/questions/357484

The coordinates have mean zero and unit second moment. Every real linear combination
of finitely many coordinates is subgaussian, expressed by the equivalent exponential
square moment condition. The question asks whether the absolute relative bias of the
Euclidean norm must tend to zero when the coordinates may be dependent.
-/

namespace OMA.S_mo_357484

open MeasureTheory Filter
open scoped BigOperators Topology

def Subgaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop :=
  Measurable Y ∧ ∃ r : ℝ, 0 < r ∧
    Integrable (fun ω => Real.exp (Y ω ^ 2 / r)) μ ∧
    (∫ ω, Real.exp (Y ω ^ 2 / r) ∂μ) ≤ 2

noncomputable def normPrefix {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ i : Fin n, X i ω ^ 2)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ),
    (∀ i, (∫ ω, X i ω ∂μ) = 0 ∧ (∫ ω, X i ω ^ 2 ∂μ) = 1) →
    (∀ (n : ℕ) (a : Fin n → ℝ),
      Subgaussian μ (fun ω => ∑ i : Fin n, a i * X i ω)) →
    Tendsto (fun n => |(∫ ω, normPrefix X n ω ∂μ) / Real.sqrt (n : ℝ) - 1|) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_357484
