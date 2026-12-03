import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted isometries for centered biased Bernoulli measurements

Source: https://mathoverflow.net/questions/180183

The question asks whether subtracting the mean makes biased Bernoulli
measurements satisfy the restricted isometry property with high
probability. We subtract the population mean and normalize by the row
count and the entry variance. We give an elementary, nonoptimal bound
on the failure probability. The quadratic form on a column set S is
the squared Euclidean norm of the normalized measurement of a vector
supported on S, minus the squared norm of that vector.
-/

open MeasureTheory ProbabilityTheory Finset

namespace OMA.S_mo_180183

structure BernoulliSample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m d : ℕ) (p : ℝ) where
  entry : Fin m → Fin d → Ω → ℝ
  measurable_entry : ∀ i j, Measurable (entry i j)
  binary : ∀ i j ω, entry i j ω = 0 ∨ entry i j ω = 1
  mean : ∀ i j, ∫ ω, entry i j ω ∂μ = p
  independent_columns : ∀ i j l, j ≠ l → IndepFun (entry i j) (entry i l) μ
  independent_rows : ∀ i l, i ≠ l →
    IndepFun (fun ω j => entry i j ω) (fun ω j => entry l j ω) μ

noncomputable def gram {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m d : ℕ} {p : ℝ} (A : BernoulliSample μ m d p) (ω : Ω) (i j : Fin d) : ℝ :=
  (∑ r, (A.entry r i ω - p) * (A.entry r j ω - p)) / ((m : ℝ) * (p * (1-p)))

noncomputable def rip {d : ℕ} (G : Fin d → Fin d → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (s : Finset (Fin d)), s.card ≤ k → ∀ x : Fin d → ℝ,
    |∑ i ∈ s, ∑ j ∈ s, x i * (G i j - if i = j then 1 else 0) * x j| ≤
      δ * ∑ i ∈ s, (x i) ^ 2

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m d k : ℕ} {p δ : ℝ} (A : BernoulliSample μ m d p),
    0 < m → 0 < k → 0 < p → p < 1 → 0 < δ →
    μ {ω | ¬ rip (gram A ω) k δ} ≤
      ENNReal.ofReal (((d : ℝ) ^ 2 * (k : ℝ) ^ 2) /
        ((m : ℝ) * (p * (1-p) * δ) ^ 2)) := by
  sorry

end OMA.S_mo_180183
