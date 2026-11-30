import Mathlib

/-!
# Radial limits of bounded outer functions

Source: https://mathoverflow.net/questions/387505
Credit: @pankajarm

What is stated:
It is false that every non-invertible bounded outer function f on the open unit
disk has radial limit 0 at some point of the unit circle.

Reading choices:
- An outer function on the open unit disk is defined via the standard
  Herglotz-Poisson exponential representation
  f(z) = c * exp((1 / (2 * pi)) * integral_0^{2*pi} ((e^{is} + z) / (e^{is} - z)) * psi(s) ds)
  with |c| = 1 and psi in L^1([0, 2*pi], R), together with holomorphicity on
  the open unit disk Metric.ball (0 : C) 1.
- Non-invertibility of a bounded outer function is read as non-invertibility in
  the Banach algebra H^infty(D) of bounded holomorphic functions on the open
  unit disk (equivalently, 1/f is unbounded on the disk).
- Radial limit 0 at e^{i * theta} is Filter.Tendsto (fun r => f (r * e^{i * theta}))
  (nhdsWithin 1 (Set.Iio 1)) (nhds 0).

Asks left out:
None; this is the complete yes/no question asked.

How it is settled:
Disproved by the explicit counterexample from the answer: psi = -phi where
phi(s) = 2^n on [2^{-n}, 2^{-n} + 8^{-n}] for n >= 1 and 0 elsewhere.
Then |f(z)| <= 1 on D, inf_{z in D} |f(z)| = 0 (so f is not invertible in
H^infty(D)), and for every theta in R, |f(r * e^{i * theta})| is bounded below
by a positive constant as r -> 1^-, so f never has radial limit 0.
-/

namespace OMA.S_mo_387505

/-- A holomorphic function on the open unit disk is an outer function if it admits
the Herglotz-Poisson exponential representation for some unimodular constant `c`
and real-valued `L¹` boundary weight `ψ` on `[0, 2π]`. -/
def IsOuterFunction (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
  ∃ (c : ℂ) (ψ : ℝ → ℝ),
    ‖c‖ = 1 ∧
    IntervalIntegrable ψ MeasureTheory.volume 0 (2 * Real.pi) ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      f z = c * Complex.exp
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            ((Complex.exp ((s : ℂ) * Complex.I) + z) /
              (Complex.exp ((s : ℂ) * Complex.I) - z)) * (ψ s : ℂ))

/-- Boundedness on the open unit disk. -/
def IsBoundedOnDisk (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ C

/-- Invertibility in the algebra `H^∞(𝔻)` of bounded holomorphic functions on the open unit disk. -/
def IsInvertibleInHInfty (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    IsBoundedOnDisk g ∧
    ∀ z : ℂ, ‖z‖ < 1 → f z * g z = 1

/-- `f` has radial limit `0` at `e^{iθ}`. -/
def HasRadialLimitZero (f : ℂ → ℂ) (θ : ℝ) : Prop :=
  Filter.Tendsto
    (fun r : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (nhdsWithin 1 (Set.Iio 1))
    (nhds 0)

theorem main :
    ¬ ∀ f : ℂ → ℂ,
      IsOuterFunction f →
      IsBoundedOnDisk f →
      ¬ IsInvertibleInHInfty f →
      ∃ θ : ℝ, HasRadialLimitZero f θ := by
  sorry

end OMA.S_mo_387505
