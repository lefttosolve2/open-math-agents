import Mathlib

/-!
# Repeated-root limits of the Boussinesq propagators

Oussama Ben Said, Uddhaba Raj Pandey, and Jiahong Wu,
*The stabilizing effect of the temperature on buoyancy-driven fluids*,
Lemma 2.1, the two limits following equation (2.5).
https://arxiv.org/abs/2005.11661

The Fourier symbols in (2.3) are quotients in the two characteristic roots.
When the second root approaches the first, both symbols have finite limits.
-/

namespace OMA.S_arxiv_2005_11661

open Filter Topology

theorem main : ∀ (l t : ℂ),
    Tendsto (fun μ : ℂ => (Complex.exp (l * t) - Complex.exp (μ * t)) / (l - μ))
        (𝓝[≠] l) (𝓝 (t * Complex.exp (l * t))) ∧
    Tendsto (fun μ : ℂ =>
        (l * Complex.exp (μ * t) - μ * Complex.exp (l * t)) / (l - μ))
        (𝓝[≠] l) (𝓝 (Complex.exp (l * t) - l * t * Complex.exp (l * t))) := by
  sorry

end OMA.S_arxiv_2005_11661
