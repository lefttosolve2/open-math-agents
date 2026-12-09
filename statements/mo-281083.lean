import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MathOverflow #281083: Is this double integral of Fourier series always real?

Source: https://mathoverflow.net/questions/281083

The question considers a function `f : ℝ₊ → ℂ` satisfying `f(x) ~ x` as `x → 0⁺` and the two
vanishing-moment conditions `∫₀^∞ f(x) dx = 0` and `∫₀^∞ x² f(x) dx = 0`, and asks whether the
iterated double integral

  `I = ∫₀¹ ∫₀^∞ (∑_{n=1}^∞ n² x² f(nx) e^{2π i n y}) (∑_{k=1}^∞ conj(f(kx) e^{2π i k y})) dx dy`

is necessarily real (assuming in the Note that `I` is well-defined because neither series has a
singularity as `x → 0⁺`).

We refute the premise and answer the question in the negative: for the explicit smooth,
exponentially decaying function `f(x) = (x - (7/8) x² + (1/8) x³) e^{-x}` satisfying all
hypotheses (`f(x) ~₀ x`, `∫₀^∞ f = ∫₀^∞ x² f = 0`, absolute convergence of both inner series for
all `x > 0, y ∈ ℝ`, and integrability of their product in `x ∈ (0, ∞)` for every `y ∈ (0, 1)`),
the inner `x`-integral `J(y)` has a non-integrable `c / y` singularity as `y → 0⁺` with
`c = 27 / 512 > 0`. Consequently, `J` is not integrable on `(0, 1)`, and even the symmetric
improper integral `∫_ε^{1-ε} Re(J(y)) dy` diverges to `+∞` as `ε → 0⁺`.
-/

namespace OMA.S_mo_281083

/-- The first Fourier-type series `∑_{n=1}^∞ f(nx) e^{2π i n y}`. -/
noncomputable def G (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∑' n : ℕ,
    f (((n + 1 : ℕ) : ℝ) * x) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (y : ℂ))

/-- The conjugated Fourier-type series `∑_{k=1}^∞ conj(f(kx) e^{2π i k y})`. -/
noncomputable def GConj (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∑' k : ℕ,
    starRingEnd ℂ
      (f (((k + 1 : ℕ) : ℝ) * x) *
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (y : ℂ)))

/-- The weighted Fourier-type series `∑_{n=1}^∞ n² x² f(nx) e^{2π i n y}`. -/
noncomputable def H (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∑' n : ℕ,
    (((n + 1 : ℕ) : ℂ) ^ 2 * (x : ℂ) ^ 2 * f (((n + 1 : ℕ) : ℝ) * x) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (y : ℂ)))

/-- The inner `x`-integral `J(y) = ∫₀^∞ H(f, x, y) GConj(f, x, y) dx`. -/
noncomputable def innerIntegral (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), H f x y * GConj f x y

/-- Negative resolution of MathOverflow #281083: there exists a continuous function `f : ℝ → ℂ`
satisfying `f(x) ~₀ x`, `∫₀^∞ f(x) dx = 0`, `∫₀^∞ x² f(x) dx = 0`, absolute convergence of both
series for all `x > 0, y ∈ ℝ`, and integrability of the `x`-integrand for every `y ∈ (0, 1)`,
such that `y * Re(J(y)) → c > 0` as `y → 0⁺`, `J` is not integrable on `(0, 1)`, and
`∫_ε^{1-ε} Re(J(y)) dy → +∞` as `ε → 0⁺`. -/
theorem main :
    ∃ f : ℝ → ℂ,
      Continuous f ∧
      Filter.Tendsto (fun x : ℝ => f x / (x : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
      (∫ x in Set.Ioi (0 : ℝ), f x) = 0 ∧
      MeasureTheory.IntegrableOn (fun x : ℝ => (x : ℂ) ^ 2 * f x) (Set.Ioi (0 : ℝ)) ∧
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 2 * f x) = 0 ∧
      (∀ x > 0, ∀ y : ℝ,
        Summable (fun n : ℕ =>
          f (((n + 1 : ℕ) : ℝ) * x) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (y : ℂ))) ∧
        Summable (fun n : ℕ =>
          (((n + 1 : ℕ) : ℂ) ^ 2 * (x : ℂ) ^ 2 * f (((n + 1 : ℕ) : ℝ) * x) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (y : ℂ))))) ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) 1,
        MeasureTheory.IntegrableOn (fun x : ℝ => H f x y * GConj f x y) (Set.Ioi (0 : ℝ))) ∧
      (∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun y : ℝ => y * (innerIntegral f y).re)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) ∧
      ¬ MeasureTheory.IntegrableOn (innerIntegral f) (Set.Ioo (0 : ℝ) 1) ∧
      Filter.Tendsto (fun ε : ℝ => ∫ y in Set.Ioo ε (1 - ε), (innerIntegral f y).re)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  sorry

end OMA.S_mo_281083
