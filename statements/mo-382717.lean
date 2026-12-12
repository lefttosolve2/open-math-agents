import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Initial-value approximations for the forced Duffing oscillator

Source: Andrew, MathOverflow 382717 (31 January 2021)
https://mathoverflow.net/questions/382717/solve-nonlinear-forced-and-damped-duffing-oscillator
Credit: @MacChan1203

The question asks for an approximate expression for the motion at a given
time with the forcing retained. We give finite expressions indexed by the
number of time steps. Their limits recover the motion for **both** the
original initial-value problem and the amplitude/phase equations as printed.
The latter reconstruct a cos(Ω t - Ψ), since φ = (Ω - ω₀)t - Ψ.
No assertion that the two models coincide is intended.

The interval may be any forward interval of existence. The polar equations
themselves require nonzero ω₀ and a. No smallness condition is imposed on the
force, damping, or detuning. The separate follow-up on resonance overlap
does not specify a pair of resonances and is outside this initial-value question.
-/

namespace OMA.S_mo_382717
open Set Filter Topology
noncomputable section

abbrev State := ℝ × ℝ × ℝ

/-- Forward Euler with an explicit clock. The coordinates are time, position
and velocity, or time, amplitude and phase difference. -/
def step (F : State → State) (h : ℝ) (u : State) : State := u + h • F u

def approx (F : State → State) (u : State) (T : ℝ) (n : ℕ) : State :=
  (step F (T / ((n : ℝ) + 1)))^[n + 1] u

def duffing (ω γ β f Ω : ℝ) (u : State) : State :=
  (1, u.2.2, f * Real.cos (Ω * u.1) - ω ^ 2 * u.2.1 -
    2 * γ * u.2.2 - β * u.2.1 ^ 3)

def polar (ω₀ γ β f Ω : ℝ) (u : State) : State :=
  (1, -γ * u.2.1 + f / (2 * ω₀) * Real.sin u.2.2,
    Ω - ω₀ + 3 * β * u.2.1 ^ 2 / (8 * ω₀) -
      f / (2 * ω₀ * u.2.1) * Real.cos u.2.2)

def motion (Ω T : ℝ) (u : State) : ℝ := u.2.1 * Real.cos (Ω * T - u.2.2)

theorem main : ∀ ω ω₀ γ β f Ω T : ℝ, 0 ≤ T →
    (∀ x v : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧
      HasDerivAt v (f * Real.cos (Ω * t) - ω ^ 2 * x t -
        2 * γ * v t - β * x t ^ 3) t) →
      Tendsto (fun n => (approx (duffing ω γ β f Ω) (0, x 0, v 0) T n).2)
        atTop (𝓝 (x T, v T))) ∧
    (ω₀ ≠ 0 → ∀ a ψ : ℝ → ℝ, (∀ t ∈ Icc 0 T, a t ≠ 0 ∧
      HasDerivAt a (-γ * a t + f / (2 * ω₀) * Real.sin (ψ t)) t ∧
      HasDerivAt ψ (Ω - ω₀ + 3 * β * a t ^ 2 / (8 * ω₀) -
        f / (2 * ω₀ * a t) * Real.cos (ψ t)) t) →
      Tendsto (fun n => motion Ω T (approx (polar ω₀ γ β f Ω) (0, a 0, ψ 0) T n))
        atTop (𝓝 (a T * Real.cos (Ω * T - ψ T)))) := by
  sorry

end
end OMA.S_mo_382717
