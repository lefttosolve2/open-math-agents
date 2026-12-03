import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Guessing of the nth prime from the super-regularized product of primes

Source: https://mathoverflow.net/questions/340080

The proposed datum is the Abel–Plana correction integral for the logarithm
`F` of the interpolated prime function. We use holomorphy on a neighborhood
of the closed right half-plane, reality on the nonnegative real axis,
absolute integrability of the correction, and the normalization `F 0 = 0`.
The adjoined value 1 is at index 0, so the first actual prime 2 is at index 1.

The first assertion asks what the proposed datum adds to any growth estimate,
bound, or other prior constraint on the integer samples. It characterizes
exactly the possible sample sequences with and without a prescribed value of
the integral. The second assertion exhibits an interpolant with the proposed
integral, the leading asymptotic, and an incorrect value for the first prime.
-/

namespace OMA.S_mo_340080

open Filter MeasureTheory Set
open scoped Topology

noncomputable def correctionIntegrand (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  Complex.I * (F ((t : ℂ) * Complex.I) - F (-(t : ℂ) * Complex.I)) /
    (Real.exp (2 * Real.pi * t) - 1 : ℝ)

noncomputable def correction (F : ℂ → ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), correctionIntegrand F t

def HolomorphicOnRight (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w

def Admissible (F : ℂ → ℂ) : Prop :=
  HolomorphicOnRight F ∧
    (∀ x : ℝ, 0 ≤ x → (F (x : ℂ)).im = 0) ∧
    F 0 = 0 ∧ IntegrableOn (correctionIntegrand F) (Ioi (0 : ℝ))

noncomputable def samples (F : ℂ → ℂ) (n : ℕ) : ℝ :=
  Real.exp (F (n : ℂ)).re

theorem main :
    (∀ (s : ℕ → ℝ) (c : ℝ),
      (∃ F, Admissible F ∧ samples F = s) ↔
        ∃ F, Admissible F ∧ samples F = s ∧ correction F = (c : ℂ)) ∧
    (∃ F, Admissible F ∧ correction F = (Real.log (4 * Real.pi ^ 2) : ℂ) ∧
      Tendsto (fun n : ℕ ↦ samples F n / ((n : ℝ) * Real.log n)) atTop (𝓝 1) ∧
      samples F 1 ≠ 2) := by sorry

end OMA.S_mo_340080
