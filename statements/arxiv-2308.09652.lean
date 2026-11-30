import Mathlib

/-!
# Euler product derivative in the divisor equation

Georg Oberdieck and Maximilian Schimpf, *Pandharipande-Thomas theory of elliptic threefolds,
quasi-Jacobi forms and holomorphic anomaly equations*, the logarithmic-derivative identity
in the proof of Lemma 3.3.
https://arxiv.org/abs/2308.09652

The derivative Dτ = q d/dq of the product of 1 − qⁿ for n ≥ 1 is the product times
−G₂(q) − 1/24. Here q = exp(2πiτ) on the upper half-plane, so Dτ is expressed
as (2πi)⁻¹ d/dτ and G₂ is the paper's normalization −E₂/24.
-/

namespace OMA.S_arxiv_2308_09652

open scoped Real

noncomputable def eulerProduct (τ : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - ModularForm.eta_q n τ)

theorem main : ∀ (τ : UpperHalfPlane),
    deriv eulerProduct τ / (2 * (Real.pi : ℂ) * Complex.I) =
      (EisensteinSeries.E2 τ / 24 - 1 / 24) * eulerProduct τ := by
  sorry

end OMA.S_arxiv_2308_09652
