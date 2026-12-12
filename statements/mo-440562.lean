import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Entropy between two diffusion laws with common volatility
Source: https://mathoverflow.net/questions/440562

Work on the canonical space under the first path law, for a common initial
law. Use the reverse Girsanov density as input, e.g. under weak uniqueness,
nonvanishing volatility and Novikov's condition for the drift change.
M is the true martingale part of that exponential, the integral of
(b₂ - b₁)/σ against the first Brownian motion. Finite expected energy
ensures the required square integrability. This is a path law density,
not just a density on an auxiliary driving space.

The answer contains no stochastic integral. The singular case explains
why the formula needs hypotheses on the laws in the first place.
-/

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace OMA.S_mo_440562

noncomputable def energy {Ω : Type} (T : ℝ) (X : ℝ → Ω → ℝ)
    (b₁ b₂ σ : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Ioc 0 T, ((b₁ t (X t ω) - b₂ t (X t ω)) / σ t (X t ω)) ^ 2

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    (¬ P ≪ Q → klDiv P Q = ∞) ∧
    ∀ (T : ℝ) (X : ℝ → Ω → ℝ) (b₁ b₂ σ : ℝ → ℝ → ℝ)
      (F : Filtration ℝ m) (M : ℝ → Ω → ℝ), 0 ≤ T → P ≪ Q →
      Martingale M F P → M 0 =ᵐ[P] 0 →
      Integrable (energy T X b₁ b₂ σ) P →
      (∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal =
        Real.exp (M T ω - energy T X b₁ b₂ σ ω / 2)) →
      klDiv P Q = ENNReal.ofReal ((∫ ω, energy T X b₁ b₂ σ ω ∂P) / 2) := by
  sorry

end OMA.S_mo_440562
