import OMAStatements.S_mo_337577

-- Reduction mo-337577.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_337577_R1

open OMA.S_mo_337577

def H1 : Prop := -- 1. Fundamental Bayes Properties (Symmetry, Orthogonality, and Bayes MSE Optimality)
    (∀ (n : ℕ), 0 < n →
      ∀ (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
          postMean π f (x ∘ σ) = postMean π f x) ∧
        (∀ g : (Fin n → ℝ) → ℝ, Measurable g →
          Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
            (π.prod (iidMeasure n f)) →
          ∫ r : ℝ, (∫ z : Fin n → ℝ,
            (postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)
            ∂(iidMeasure n f)) ∂π = 0) ∧
        (bayesMSE n π f ≤ σsq / (n : ℝ)) ∧
        (bayesMSE n π f ≤ (σsq * τsq) / ((n : ℝ) * τsq + σsq)))

def H2 : Prop := -- 2. Exact Change-of-Measure + Exchangeability Representation
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r c : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (∀ i : Fin n,
          ∫ z : Fin n → ℝ,
            (postMean π f (shiftAt i Δ (fun j => r + z j)) -
              postMean π f (fun j => r + z j)) ∂(iidMeasure n f) =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f)) ∧
        (condSensitivity hn π f Δ r =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i)) ∂(iidMeasure n f)))

def H3 : Prop := -- 3. Sharp Universal O(1/n) Unconditional Sensitivity Bounds
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq Δ : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq → ShiftChiSq f Δ →
        (|sensitivity hn π f Δ| ≤ Real.sqrt (σsq * chiSqShift f Δ) / (n : ℝ)) ∧
        (|sensitivity hn π f Δ| ≤
          Real.sqrt ((σsq * τsq) / ((n : ℝ) * τsq + σsq)) *
            Real.sqrt (chiSqShift f Δ / (n : ℝ))))

def H4 : Prop := -- 4. Sharp Conditional-on-R Sensitivity Bounds
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condVar n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ))) ∧
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condMSE n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ)))) ∧ -- 5. Exact Gaussian-Gaussian Closed Form & Sharpness of the Θ(1/n) Rate
    (∀ (n : ℕ) (hn : 0 < n) (μ₀ τ σ Δ : ℝ), 0 < τ → 0 < σ →
        PriorModel (gaussPrior μ₀ τ) μ₀ (τ ^ 2) ∧
        NoiseModel (gaussDensity σ) (σ ^ 2) ∧
        ShiftChiSq (gaussDensity σ) Δ ∧
        (chiSqShift (gaussDensity σ) Δ = Real.exp (Δ ^ 2 / σ ^ 2) - 1) ∧
        (∀ x : Fin n → ℝ,
          postMean (gaussPrior μ₀ τ) (gaussDensity σ) x =
            (σ ^ 2 * μ₀ + τ ^ 2 * ∑ i : Fin n, x i) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ r : ℝ,
          condSensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ r =
            (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (sensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ =
          (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ (π : Measure ℝ) (μR τsq : ℝ), PriorModel π μR τsq →
          |sensitivity hn π (gaussDensity σ) Δ| ≤
            σ * Real.sqrt (Real.exp (Δ ^ 2 / σ ^ 2) - 1) / (n : ℝ)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_337577.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_337577_R1
