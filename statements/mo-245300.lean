import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform mean-square-error estimates

Source: https://mathoverflow.net/questions/245300

For iid real observations, the question asks for a faster bound on the
expectation of the supremum of squared empirical errors under weaker
regularity assumptions. The author's clarification includes a finite moment
of order $r>0$ and gives exponent $2r/(3r+2)$, in particular $2/5$
for a finite first moment. The estimate below gives exponent $r/(r+1)$
for every $r>0$, hence $1/2$ for a first moment. A uniform Lipschitz
bound includes the stated uniformly bounded derivative assumption by the
mean value theorem. The common law is arbitrary subject to the moment
condition. The constant is independent of the sample size.
-/

namespace OMA.S_mo_245300

open MeasureTheory ProbabilityTheory

/-- The supremum of squared errors for a deterministic sample, with the
population means taken under the common observation law. -/
noncomputable def sampleLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (F : Set (ℝ → ℝ)) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun f : ℝ → ℝ =>
    ((∑ i : Fin n, f (x i)) / (n : ℝ) - ∫ ω, f (Y ω) ∂μ) ^ 2) '' F)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ) (_ : ∀ i, Measurable (X i)) (_ : iIndepFun X μ)
      (_ : ∀ i, Measure.map (X i) μ = Measure.map (X 0) μ)
      (F : Set (ℝ → ℝ)) (B : ℝ) (L : NNReal) (_ : 0 ≤ B)
      (_ : ∀ f ∈ F, (∀ x, |f x| ≤ B) ∧ LipschitzWith L f)
      (r : ℝ) (_ : 0 < r) (_ : Integrable (fun ω => |X 0 ω| ^ r) μ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
        (∫ ω, sampleLoss μ (X 0) F n (fun i => X i ω) ∂μ) ≤
          C * (n : ℝ) ^ (-r / (r + 1)) := by
  sorry

end OMA.S_mo_245300
