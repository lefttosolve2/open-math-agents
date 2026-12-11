import Mathlib

/-!
# Uniform bounds for the high-frequency Camassa–Holm test profile

Jinlu Li, Xing Wu, Yanghai Yu, and Weipeng Zhu,
*Non-uniform dependence on initial data for the Camassa-Holm equation
in the critical Besov space*, Lemma 3.1, equation (3.5).
https://arxiv.org/abs/2007.04501

The even Fourier cutoff has an inverse transform given by a cosine integral
over its support. The oscillatory profile is uniformly of size two to the
power minus three halves n, and its derivative of size two to the power
minus one half n, both relative to the cutoff transform at zero.
-/

namespace OMA.S_arxiv_2007_04501

open MeasureTheory

noncomputable def inverseCutoff (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ * Real.cos (x * ξ)

noncomputable def highProfile (χ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (((Real.sqrt 2) ^ n) ^ 3)⁻¹ * inverseCutoff χ x *
    Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x)

theorem main : ∀ χ : ℝ → ℝ, ContDiff ℝ ⊤ χ → Function.Even χ →
    (∀ ξ, 0 ≤ χ ξ) →
    (∀ ξ, |ξ| ≤ 1 / 4 → χ ξ = 1) →
    (∀ ξ, 1 / 2 ≤ |ξ| → χ ξ = 0) →
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (x : ℝ),
      |highProfile χ n x| ≤ C * (((Real.sqrt 2) ^ n) ^ 3)⁻¹ * inverseCutoff χ 0 ∧
      |deriv (highProfile χ n) x| ≤ C * ((Real.sqrt 2) ^ n)⁻¹ * inverseCutoff χ 0 := by
  sorry

end OMA.S_arxiv_2007_04501
