import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Hull

/-!
# Quantitative multivariate CLT from quantitative CLT of linear combinations

Source: https://mathoverflow.net/questions/483855 (Besfort)
Credit: @tsuff10-max (Tsuff Bismuth), with OpenAI Codex

The question does not specify a multivariate metric. We use the classical
multivariate Berry–Esseen convention of uniform error over convex Borel sets.
We ask for the minimal consequence of a quantitative estimate, namely a
vanishing upper bound, without prescribing an exponent. A refutation therefore
rules out any vanishing rate for this metric. Other metrics may behave differently.

Each row is specified by its joint law. The comparison law is characterized
by its centered Gaussian projections with the full matching covariance.
The small off-diagonal condition is uniform convergence to zero, in particular
eventual smallness for any fixed absolute threshold. Multiplication by d^A
keeps the direction and cutoff inside the uniform quantifier.
-/

namespace OMA.S_mo_483855
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

abbrev Row (d : ℕ) := Fin d → ℝ

def linearObs {d : ℕ} (c x : Row d) : ℝ := ∑ i, c i * x i

def second {d : ℕ} (μ : Measure (Row d)) (i j : Fin d) : ℝ :=
  ∫ x, x i * x j ∂μ

def unitRow {d : ℕ} (μ : Measure (Row d)) : Prop :=
  ∀ i : Fin d, MemLp (fun x => x i) 2 μ ∧ (∫ x, x i ∂μ) = 0 ∧ second μ i i = 1

def matchingGaussian {d : ℕ} (μ γ : Measure (Row d)) : Prop :=
  ∀ c : Row d, γ.map (linearObs c) =
    gaussianReal 0 (∑ i, ∑ j, c i * c j * second μ i j).toNNReal

def cdfError {d : ℕ} (μ γ : Measure (Row d)) (c : Row d) (t : ℝ) : ℝ :=
  |μ.real (linearObs c ⁻¹' Set.Iic t) - γ.real (linearObs c ⁻¹' Set.Iic t)|

theorem main :
    ∀ μ γ : ∀ d, Measure (Row d),
    (∀ d, 0 < d → IsProbabilityMeasure (μ d) ∧ IsProbabilityMeasure (γ d) ∧
      unitRow (μ d) ∧ matchingGaussian (μ d) (γ d)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d, i ≠ j →
      |second (μ d) i j| ≤ ε) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
      ∀ (c : Row d) (t : ℝ), (d : ℝ)^A * cdfError (μ d) (γ d) c t ≤ C) →
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ d : ℕ, 0 < d → ∀ K : Set (Row d), MeasurableSet K → Convex ℝ K →
        |(μ d).real K - (γ d).real K| ≤ r d := by
  sorry

end
end OMA.S_mo_483855
