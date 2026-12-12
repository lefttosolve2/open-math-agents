import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Separated modes without symmetric boundary conditions
Source: https://mathoverflow.net/questions/36837
See also the discussion of diagonalization at https://mathoverflow.net/a/37148.

One must distinguish the standard exponentials, orthogonal spectral
series and more general expansions by separated eigenmodes. For the
last interpretation symmetry is not necessary. On [0,1] impose
  u(1)=exp(1)u(0),  u'(1)=exp(1)u'(0).
The modes exp((1+2πin)x) satisfy both conditions. Already mode 1
gives a non-real eigenvalue of -d²/dx², impossible for a symmetric
operator. Multiplication by exp(x) is a bounded invertible change
of basis on the interval. We transfer the usual L² Fourier expansion
to these modes and verify the spatial and temporal mode equations.
For wave data use both signs of the temporal frequency. Extension from
finite sums to classical solutions requires the usual data regularity.

For a regular self-adjoint problem the compact resolvent gives an
orthonormal eigenbasis; the relevant symmetry condition uses the
two-function Green boundary form, not vanishing of the individual
endpoint product. Literal periodic exponentials have more restrictive
boundary traces than general eigenmodes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_36837

noncomputable def phase (n : ℤ) := (n : ℂ) * (2 * Real.pi * Complex.I)
noncomputable def rate (n : ℤ) := 1 + phase n
noncomputable def mode (z : ℂ) (x : ℝ) := Complex.exp (z * x)

def expands (u : ℤ → ℝ → ℂ) : Prop :=
  ∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) → ∃ c : ℤ → ℂ,
    Tendsto (fun S : Finset ℤ => eLpNorm
      (fun x => f x - ∑ n ∈ S, c n * u n x) 2 (volume.restrict (Ioc (0:ℝ) 1)))
      atTop (𝓝 0)

theorem main :
    (∀ n, let z := rate n
      mode z 1 = Complex.exp 1 * mode z 0 ∧
      deriv (mode z) 1 = Complex.exp 1 * deriv (mode z) 0 ∧
      (∀ x, deriv (deriv (mode z)) x = z^2 * mode z x) ∧
      (∀ t, deriv (mode (z^2)) t = z^2 * mode (z^2) t) ∧
      (∀ t, deriv (deriv (mode (-z))) t = z^2 * mode (-z) t)) ∧
    (-(rate 1)^2).im ≠ 0 ∧
    (expands (fun n => mode (phase n)) → expands (fun n => mode (rate n))) := by
  sorry

end OMA.S_mo_36837
