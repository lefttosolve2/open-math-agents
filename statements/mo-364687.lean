import Mathlib

/-!
# Vector-valued interpolation for sublinear operators

Source: https://mathoverflow.net/questions/364687
Credit: @bufoproover

Tony419 asks whether the mixed-norm Riesz–Thorin mapping conclusion cited
from Exercise 4.5.2 of Grafakos's Classical Fourier Analysis still holds if
the linear operator is replaced by the coordinatewise operator
`T (f_j)_j = (M f_j)_j`. The post specifies sublinearity by the pointwise
inequality `|M (f + g) (x)| ≤ |M f (x)| + |M g (x)|` for every `x`.
No absolute homogeneity is assumed.

Let `p₀, q₀, p₁, q₁, r₀, s₀, r₁, s₁` belong to `[1, ∞]` and let
`0 < θ < 1`. For each of `a = p, q, r, s`, define `a` by
`1/a = (1 - θ)/a₀ + θ/a₁`, with `1/∞ = 0`. Suppose that for both
`i = 0` and `i = 1`, `T` maps `L^{pᵢ}(ℝⁿ, ℓ^{rᵢ})` into
`L^{qᵢ}(ℝⁿ, ℓ^{sᵢ})`. The affirmative assertion is that `T` maps
`L^p(ℝⁿ, ℓ^r)` into `L^q(ℝⁿ, ℓ^s)`. These are membership assertions,
not uniform norm estimates.

The dimension `n` is a positive integer, and the `d` in the post's
pointwise inequality is interpreted as the same dimension. Scalar
functions are complex-valued, and the sequences are indexed by all
natural numbers starting at zero. Mixed-space membership requires
almost-everywhere measurability of each coordinate and finiteness of the
outer Lebesgue norm of the pointwise sequence norm. The inner norm is
taken with counting measure, so at exponent `∞` it is the supremum over
all coordinates; the outer norm at exponent `∞` is the Lebesgue essential
supremum.

The common scalar domain is `L^{p₀}(ℝⁿ) + L^{p₁}(ℝⁿ)`. The operator is
written on representatives and preserves almost-everywhere equality on
that domain so that it acts on the Lebesgue classes. The pointwise
inequality is imposed on pairs of representatives in the common domain.
The values of the total extension outside that domain are immaterial.
-/

namespace OMA.S_mo_364687

open MeasureTheory

abbrev ScalarFunction (n : ℕ) := (Fin n → ℝ) → ℂ

def InScalarSum {n : ℕ} (p₀ p₁ : ENNReal) (f : ScalarFunction n) : Prop :=
  ∃ (g : Lp ℂ p₀ (volume : Measure (Fin n → ℝ)))
    (h : Lp ℂ p₁ (volume : Measure (Fin n → ℝ))),
    f =ᵐ[volume] (fun x => g x + h x)

def MixedMemLp {n : ℕ} (p r : ENNReal) (F : ℕ → ScalarFunction n) : Prop :=
  (∀ j, AEStronglyMeasurable (F j) volume) ∧
    MemLp (fun x => eLpNorm (fun j => F j x) r Measure.count) p volume

theorem main :
    ∀ (n : ℕ) (p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ENNReal) (θ : ℝ),
      0 < n →
      1 ≤ p₀ → 1 ≤ q₀ → 1 ≤ p₁ → 1 ≤ q₁ →
      1 ≤ r₀ → 1 ≤ s₀ → 1 ≤ r₁ → 1 ≤ s₁ →
      0 < θ → θ < 1 →
      ENNReal.ofReal (1 - θ) / p₀ + ENNReal.ofReal θ / p₁ = 1 / p →
      ENNReal.ofReal (1 - θ) / q₀ + ENNReal.ofReal θ / q₁ = 1 / q →
      ENNReal.ofReal (1 - θ) / r₀ + ENNReal.ofReal θ / r₁ = 1 / r →
      ENNReal.ofReal (1 - θ) / s₀ + ENNReal.ofReal θ / s₁ = 1 / s →
      ∀ (M : ScalarFunction n → ScalarFunction n),
        (∀ f g : ScalarFunction n, InScalarSum p₀ p₁ f → InScalarSum p₀ p₁ g →
          (f =ᵐ[volume] g) → (M f =ᵐ[volume] M g)) →
        (∀ f g : ScalarFunction n, InScalarSum p₀ p₁ f → InScalarSum p₀ p₁ g →
          ∀ x : Fin n → ℝ, ‖M (f + g) x‖ ≤ ‖M f x‖ + ‖M g x‖) →
        (∀ F : ℕ → ScalarFunction n,
          MixedMemLp p₀ r₀ F → MixedMemLp q₀ s₀ (fun j => M (F j))) →
        (∀ F : ℕ → ScalarFunction n,
          MixedMemLp p₁ r₁ F → MixedMemLp q₁ s₁ (fun j => M (F j))) →
        ∀ F : ℕ → ScalarFunction n,
          MixedMemLp p r F → MixedMemLp q s (fun j => M (F j)) := by
  sorry

end OMA.S_mo_364687
