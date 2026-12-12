import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weak Biot–Savart identity with the normalization of the question

Source https://mathoverflow.net/questions/378937 by Maximilian Janisch.
Argument and formalization by @siddsg7.

Identify vectors with complex numbers. The printed kernel
(−x₂,x₁)/|x|² is i/conj(x), so the conjugate of its convolution
with real vorticity is the integral of −i ω(y)/(x−y). With this
choice the curl is 2π ω, not ω. Divide velocity by 2π to get ω.

For a real test function φ the real and imaginary parts of
conj(w) (φ_x + i φ_y), integrated, are the actions of −div w
and curl w, respectively. We prove the complex identity for every
complex-valued smooth compactly supported test. Taking φ nonnegative
nonzero and ω its real part for a real bump also witnesses failure
of the stated normalization.

We take measurable representatives and express finite L^p membership
by integrability of powers. Write a and b for the ordinary conjugate
exponents of Q₀ and Q₁, hence 2 < a and b < 2. We show absolute
convergence at every point and justify Fubini by a uniform bound.
-/

namespace OMA.S_mo_378937
open Set MeasureTheory Complex
open scoped ContDiff Real ComplexConjugate
noncomputable section

def barD (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (fderiv ℝ F w 1 + I * fderiv ℝ F w I) / 2

def scalar (F : ℂ → ℂ) (w : ℂ) : ℂ := barD F w / w

def Test (F : ℂ → ℂ) : Prop := ContDiff ℝ ∞ F ∧ HasCompactSupport F

def density (vort : ℂ → ℝ) (x y : ℂ) : ℂ := -I * vort y / (x-y)

def velocity (vort : ℂ → ℝ) (x : ℂ) : ℂ := conj (∫ y, density vort x y)

def Claim : Prop :=
  ∀ (p q a b : ℝ), p.HolderConjugate a → q.HolderConjugate b → 2 < a → b < 2 →
    ∀ vort : ℂ → ℝ, Measurable vort →
    Integrable (fun y => ‖vort y‖ ^ p) → Integrable (fun y => ‖vort y‖ ^ q) →
    (∃ C : ℝ, ∀ x, Integrable (density vort x) ∧ (∫ y, ‖density vort x y‖) ≤ C) ∧
    ∀ F, Test F →
    Integrable (fun x => conj (velocity vort x) * (2 * barD F x)) ∧
    (∫ x, conj (velocity vort x) * (2 * barD F x)) =
      2 * π * I * ∫ y, (vort y : ℂ) * F y

theorem main : Claim := by
  sorry

end
end OMA.S_mo_378937
