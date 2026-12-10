import Mathlib

/-!
# Convergence rate of generalized polynomial chaos for smooth functions

Source: https://mathoverflow.net/questions/297770

The asker considers a random variable `eta = g(xi)` expanded in the orthonormal polynomial basis
`phi_i` attached to the (absolutely continuous) law of `xi`, and asks whether, for a general family
of orthonormal polynomials, a `C^infinity` function `g` forces an exponential `L^2` convergence
rate of the expansion.

The claim below answers this in the negative: there is an absolutely continuous probability law `mu`
on `[-1,1]` (the arcsine law), with its orthonormal polynomials `phi_i` (`deg phi_i = i`), and a
globally `C^infinity` (compactly supported) function `g`, such that the squared `L^2(mu)` error of
the truncated expansion `sum_{i<p} <g, phi_i> phi_i` is not `O(r^{-p})` for any `r > 1`.
-/

namespace OMA.S_mo_297770

open MeasureTheory

theorem main :
    ∃ (μ : Measure ℝ) (φ : ℕ → Polynomial ℝ),
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧ μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ n, (φ n).natDegree = n) ∧
      (∀ i j, ∫ x, (φ i).eval x * (φ j).eval x ∂μ = if i = j then 1 else 0) ∧
      ∃ g : ℝ → ℝ, (∀ m : ℕ, ContDiff ℝ m g) ∧
        ∀ C r : ℝ, 1 < r → ¬ ∀ p : ℕ,
          ∫ x, (g x - ∑ i ∈ Finset.range p,
              (∫ y, g y * (φ i).eval y ∂μ) * (φ i).eval x) ^ 2 ∂μ ≤ C * (1 / r) ^ p := by
  sorry

end OMA.S_mo_297770
