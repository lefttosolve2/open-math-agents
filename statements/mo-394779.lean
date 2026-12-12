import Mathlib

/-!
# Existence and a forward equation for a family of McKean–Vlasov coefficients

Source: https://mathoverflow.net/questions/394779/
Credit: @treybeathard-jpg

In the displayed equation β does not occur. Take strictly positive paths so that
both survival indicators are identically one. For a diffusion of drift a and
volatility d with an independent copy, the drift of the expected integral is
the product-law integral meanTerm. Thus the two coefficient identities below
are sufficient by Itô calculus. For f of a standard Brownian motion, μ t is its
law and the drift and volatility are f''/2 and f'. The formalization is at the
level of these local characteristics, distribution, and PDE. It does not
construct stochastic integrals or treat a killing boundary.
-/

namespace OMA.S_mo_394779

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable def f (y : ℝ) := log (1 + exp y)
noncomputable def g (x : ℝ) := log (exp x - 1)
noncomputable def c (x : ℝ) := 1 - exp (-x)
noncomputable def A (x : ℝ) := c x * exp (-x) / 2
noncomputable def heat (t y : ℝ) := gaussianPDFReal 0 t.toNNReal y
noncomputable def p (t x : ℝ) := if 0 < x then heat t (g x) / c x else 0
noncomputable def μ (t : ℝ) : Measure ℝ := (gaussianReal 0 t.toNNReal).map f

noncomputable def gain (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 + a x) / (1 - a x * a y)

noncomputable def scale (a : ℝ → ℝ) (ν : Measure ℝ) : ℝ :=
  (1 + ∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν) /
    (1 + ∫ z : ℝ × ℝ, gain a z.1 z.2 * a z.2 ∂ν.prod ν)

noncomputable def b (a : ℝ → ℝ) (ν : Measure ℝ) (x y : ℝ) :=
  scale a ν * gain a x y - 1

noncomputable def σ (a d : ℝ → ℝ) (ν : Measure ℝ) (x y : ℝ) :=
  (1 + b a ν y x) * d x

noncomputable def meanTerm (a : ℝ → ℝ) (ν : Measure ℝ) :=
  ∫ z : ℝ × ℝ, b a ν z.1 z.2 * a z.2 ∂ν.prod ν

noncomputable def a₀ (x : ℝ) := A (max x 0)

/-- A sufficient family with no default, for the unconditional expectation in the
question. The two balance identities equate the drift and noise characteristics
for an independent copy. The second part exhibits the diffusion f(W), its
pushforward law, and its classical forward equation in divergence form. -/
theorem main :
    (∀ (a d : ℝ → ℝ), (∀ x, a x ∈ Icc (0:ℝ) (1/2)) → Measurable a →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun z : ℝ × ℝ => b a ν z.1 z.2 * a z.2) (ν.prod ν) ∧
      meanTerm a ν = 1 - scale a ν ∧
      ∀ x y, b a ν x y ∈ Icc (-1/2:ℝ) 2 ∧
        b a ν x y + meanTerm a ν = (1 + b a ν y x) * a x ∧
        σ a d ν x y = (1 + b a ν y x) * d x) ∧
    Measurable a₀ ∧ (∀ x, a₀ x ∈ Icc (0:ℝ) (1/2)) ∧
    (∀ y, 0 < f y ∧ c (f y) ∈ Ioo (0:ℝ) 1 ∧
      HasDerivAt f (c (f y)) y ∧ HasDerivAt (deriv f) (2 * a₀ (f y)) y) ∧
    (∀ t, IsProbabilityMeasure (μ t) ∧
      ∀ y z, b a₀ (μ t) (f y) (f z) + meanTerm a₀ (μ t) =
          (1 + b a₀ (μ t) (f z) (f y)) * (deriv (deriv f) y / 2) ∧
        σ a₀ c (μ t) (f y) (f z) = (1 + b a₀ (μ t) (f z) (f y)) * deriv f y) ∧
    (∀ t : ℝ, 0 < t →
      μ t = volume.withDensity (fun x => ENNReal.ofReal (p t x)) ∧
      ∀ x : ℝ, 0 < x → HasDerivAt (fun s => p s x)
        (deriv (fun y => c y * deriv (fun z => c z * p t z) y) x / 2) t) := by
  sorry

end OMA.S_mo_394779
