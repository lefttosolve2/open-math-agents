import Mathlib

/-!
# The Gaussian-smoothed path gauge has a jump

Andrea Cosso and Francesco Russo, *Crandall-Lions Viscosity Solutions for
Path-Dependent PDEs: The Case of Heat Equation*, Remark 3.1.
https://arxiv.org/abs/1911.13095

In dimension one with terminal time two and zero reference path, take the
path which jumps from zero to one at time one. The vertical smoothing of its
stopped-path distance has a fixed positive right jump given by the Gaussian
integral on (0, 2).
-/

namespace OMA.S_arxiv_1911_13095

open Set MeasureTheory ProbabilityTheory

noncomputable def smoothedGauge (t : ℝ) : ℝ :=
  (∫ z, sSup ((fun s : ℝ => |(if 1 ≤ min s t then 1 else 0) -
    (if t ≤ s then z else 0)|) '' Icc (0 : ℝ) 2) ∂gaussianReal 0 1) -
  ∫ z, |z| ∂gaussianReal 0 1

theorem main : ¬ ContinuousAt smoothedGauge 1 ∧
    ∃ ε : ℝ, 0 < ε ∧
      ε = (∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂gaussianReal 0 1) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → smoothedGauge (1 + δ) - smoothedGauge 1 = ε := by
  sorry

end OMA.S_arxiv_1911_13095
