import Mathlib

/-!
# Time derivative of a weak parabolic solution with bounded initial data

The source asks whether bounded initial data imply that the time derivative
of an energy solution is essentially bounded on the full space-time cylinder.
The negative answer below gives a counterexample on the smooth interval
`(0, π)`, for time horizon `1`, coefficient `g = 1`, and forcing `f = 0`.
The spatial variational tests have unrestricted boundary values, as in the
source's `L²(0,T;H¹(Ω))` formulation.

Source: https://mathoverflow.net/questions/159878/need-a-regularity-result-for-parabolic-pde-want-u-in-l-infty0-t-times-o
-/

namespace OMA.S_mo_159878

open Set MeasureTheory

noncomputable abbrev timeMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

noncomputable abbrev spaceMeasure : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

noncomputable abbrev cylinderMeasure : Measure (ℝ × ℝ) := timeMeasure.prod spaceMeasure

/-- The weak derivative of an interval function, tested by continuously
differentiable functions vanishing at the two endpoints. -/
def WeakDeriv (a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ p d : ℝ → ℝ, (∀ x, HasDerivAt p (d x) x) → Continuous d →
    p a = 0 → p b = 0 →
      (∫ x in a..b, v x * p x) = -(∫ x in a..b, u x * d x)

/-- A function is square-integrable on the time-space cylinder. -/
def SquareIntegrable (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (fun p : ℝ × ℝ => u p.1 p.2) 2 cylinderMeasure

/-- The scalar energy-space test class in one spatial dimension, with the
function and its spatial weak derivative represented separately. -/
def EnergyTest (φ φx : ℝ → ℝ → ℝ) : Prop :=
  SquareIntegrable φ ∧ SquareIntegrable φx ∧
  ∀ᵐ t ∂timeMeasure, WeakDeriv 0 Real.pi (φ t) (φx t)

/-- An energy solution of the homogeneous Neumann heat equation on `(0, π)`.
The time weak derivative is taken on spatial slices. Fubini identifies this
condition with the weak time derivative valued in spatial `L²`. -/
def HeatEnergySolution (u ut ux : ℝ → ℝ → ℝ) : Prop :=
  EnergyTest u ux ∧ SquareIntegrable ut ∧
  (∀ᵐ x ∂spaceMeasure, WeakDeriv 0 1 (fun t => u t x) (fun t => ut t x)) ∧
  ∀ φ φx : ℝ → ℝ → ℝ, EnergyTest φ φx →
    (∫ t, (∫ x, (ut t x * φ t x + ux t x * φx t x) ∂spaceMeasure) ∂timeMeasure) = 0

theorem main :
    ∃ u ut ux : ℝ → ℝ → ℝ,
      HeatEnergySolution u ut ux ∧
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) ∧
      MemLp (u 0) ⊤ spaceMeasure ∧
      ¬ MemLp (fun p : ℝ × ℝ => ut p.1 p.2) ⊤ cylinderMeasure := by
  sorry

end OMA.S_mo_159878
