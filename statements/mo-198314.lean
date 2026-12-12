import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytically solvable discrete-time Markov processes on a continuous state space

Source: https://mathoverflow.net/questions/198314
Credit: question by sasquires, solution by @siddsg7.

The edit asks for examples with analytic solutions to the integral equation.
On [0,1] prescribe the two endpoint transition densities and interpolate in
the old state x. The allowed parameters include every kernel of the form
1 + (a + b x) (2 y - 1) that is nonnegative on the square. The choice a = 0,
b = 1 gives genuinely state-dependent transitions and stationary density
1 + 3/5 (2 y - 1).

The update only needs the first moment of the previous law. Its image
consists of affine densities, so the problem reduces to a scalar recurrence.
We give the stationary density, prove pointwise uniqueness on the state
space for the displayed equation, and solve every step from arbitrary
initial densities. The power in the formula has base of magnitude at most
1/3, including the case of alternating errors. Values outside [0,1] do
not affect the integrals.
-/

namespace OMA.S_mo_198314
open MeasureTheory

def Density (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ (∫ x in (0 : ℝ)..1, f x) = 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x

noncomputable def line (c y : ℝ) : ℝ := 1 + c * (2*y - 1)

noncomputable def kernel (a b x : ℝ) : ℝ → ℝ := line (a + b*x)

noncomputable def update (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * kernel a b x y

noncomputable def moment (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x * x

noncomputable def stationaryCoeff (a b : ℝ) : ℝ := (6*a + 3*b) / (6 - b)

def Claim : Prop :=
  ∀ a b : ℝ, |a| ≤ 1 → |a + b| ≤ 1 →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Density (kernel a b x)) ∧
    Density (line (stationaryCoeff a b)) ∧
    update a b (line (stationaryCoeff a b)) = line (stationaryCoeff a b) ∧
    (∀ f, Density f → Set.EqOn (update a b f) f (Set.Icc 0 1) →
      Set.EqOn f (line (stationaryCoeff a b)) (Set.Icc 0 1)) ∧
    (∀ f, Density f → ∀ n : ℕ, (update a b)^[n+1] f =
      line (stationaryCoeff a b + (b/6)^n * (a + b * moment f - stationaryCoeff a b)))

theorem main : Claim := by
  sorry
end OMA.S_mo_198314
