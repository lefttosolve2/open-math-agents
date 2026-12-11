import Mathlib

/-!
# A generalization of the Monge-Kantorovich problem
Source: https://mathoverflow.net/questions/144257

A marginal-moment upper bound for the supremum of the martingale transport
cost over joint densities. The nonnegative integrals may take value infinity.
-/

namespace OMA.S_mo_144257
open MeasureTheory

noncomputable def law (μ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (μ x))

noncomputable def joint (f : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

def admissible (μ ν : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z) ∧
  Measure.map Prod.fst (joint f) = law μ ∧
  Measure.map Prod.snd (joint f) = law ν ∧
  ∀ x : ℝ, (∫ y : ℝ, y * f (x,y)) / (∫ y : ℝ, f (x,y)) = x

theorem main : ∀ (μ ν : ℝ → ℝ) (p : ℝ), 2 ≤ p →
  (⨆ (f : ℝ × ℝ → ℝ) (_ : admissible μ ν f),
    ∫⁻ z, ENNReal.ofReal (|z.1-z.2| ^ p) ∂joint f) ≤
  (∫⁻ x, ENNReal.ofReal ((2*|x|)^p) ∂law μ) +
  (∫⁻ y, ENNReal.ofReal ((2*|y|)^p) ∂law ν) := by
  sorry

end OMA.S_mo_144257
