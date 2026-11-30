import Mathlib

/-!
# Squared error of a multivariate Gaussian sample mean

https://mathoverflow.net/questions/249723

For independent samples from the same multivariate normal distribution,
the expected squared Euclidean error is the covariance trace divided by the
sample size. The spectral upper bound gives a uniform tail estimate and
hence the requested rate in probability of dimension over sample size.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_249723

noncomputable def squaredError {Ω : Type*} {n p : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : Ω) : ℝ :=
  ∑ j, ((n : ℝ)⁻¹ * (∑ i, (X i ω) j) - μ j) ^ 2

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.PosSemidef) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian μ S) P) (hInd : iIndepFun X P)
    (C : ℝ) (hC : ∀ v : Fin p → ℝ, v ⬝ᵥ (S *ᵥ v) ≤ C * (v ⬝ᵥ v)),
    (∫ ω, squaredError X μ ω ∂P) = S.trace / n ∧
    ∀ ε : ℝ, 0 < ε →
      P.real {ω | ε ≤ squaredError X μ ω} ≤ C * p / (n * ε) := by
  sorry

end OMA.S_mo_249723
