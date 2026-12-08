import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Strict positivity on the diagonal of a Schrödinger spectral kernel

Source: https://math.stackexchange.com/questions/191023
Credit: @thatoneguy006

The source asks whether the diagonal of the continuous spectral kernel in
Simon, *Schrödinger semigroups*, p. 510, is a strictly positive function of the
spatial point at spectral-almost every energy. Here we formulate the existence
of a counterexample via a spectral atom. At an eigenvalue, Simon's formula for
the diagonal is the sum of squared basis eigenfunctions divided by the mass of
the atom. An energy with a nonzero eigenspace vanishing at a common point
therefore disproves strict pointwise positivity. A bounded continuous real
potential on the line is admissible in Simon's Kato setting. Real eigenfunctions
suffice because taking real and imaginary parts preserves the equation.
For a bounded continuous potential, a square-integrable classical solution
has square-integrable second derivative by the equation and lies in the usual
Sobolev domain of the one-dimensional operator.
-/

namespace OMA.S_mse_191023

open MeasureTheory

def IsSquareIntegrableEigenfunction (V : ℝ → ℝ) (energy : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ Integrable (fun x => u x ^ 2) ∧
    ∀ x, -(deriv (deriv u) x) / 2 + V x * u x = energy * u x

theorem main :
    ∃ (V : ℝ → ℝ) (energy point : ℝ), Continuous V ∧ (∃ M : ℝ, ∀ x, |V x| ≤ M) ∧
      (∃ u, IsSquareIntegrableEigenfunction V energy u ∧ u ≠ 0) ∧
      (∀ u, IsSquareIntegrableEigenfunction V energy u → u point = 0) := by
  sorry

end OMA.S_mse_191023
